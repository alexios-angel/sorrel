//! Powers.

use crate::Multivariate;
use crate::packing::Packing;
use crate::ring::{MPoly, MPolyRing, too_large};
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_ring::Ring;

/// How many products of two terms take as long as one term by the binomial theorem, as measured.
const PER_TERM: f64 = 20.0;
/// How many products of two terms take as long as one coefficient of a dense product, as measured.
const PER_CELL: f64 = 50.0;

/// How many terms a power has when no two products have the same monomial.
fn most_terms(terms: usize, exponent: u64) -> f64 {
    let (n, k) = (exponent as f64 + terms as f64 - 1.0, exponent.min(terms as u64 - 1));
    let mut count = 1.0;
    for i in 1..=k {
        count *= (n - (k - i) as f64) / i as f64;
        if count > 1e18 {
            break;
        }
    }
    count
}

/// How long a power takes by repeated squaring, measured in products of two terms. The largest number in each
/// field says how many cells there are.
fn time_by_squares(terms: usize, largest: &[u64], exponent: u64) -> f64 {
    let sizes = |exponent: u64| {
        let cells: f64 = largest.iter().map(|&n| n as f64 * exponent as f64 + 1.0).product();
        (most_terms(terms, exponent).min(cells), cells)
    };
    let mut time = 0.0;
    for place in (0..63 - exponent.leading_zeros()).rev() {
        let done = exponent >> place;
        let ((half, _), (whole, cells)) = (sizes(done / 2), sizes(done));
        time += (half * half).min(PER_CELL * cells);
        time += if done % 2 == 1 { whole * terms as f64 } else { 0.0 };
    }
    time
}

impl<R: Multivariate> MPolyRing<R> {
    /// A power, or an error if a limit was reached or a degree is 2^63 or more.
    pub(crate) fn raise(
        &self,
        f: &MPoly<R::Element>,
        exponent: u64,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        if f.len() <= 1 || exponent <= 1 {
            return self.power_of_term(f, exponent, limits);
        }
        let largest = self.packing_of(f).largest(&f.monomials);
        let top = largest.iter().copied().max().unwrap_or(0);
        let packing = Packing::for_number(self.fields(), top.saturating_mul(exponent))?;
        // The binomials get about as long as this, in words.
        let words = exponent as f64 * (f.len() as f64).log2() / 64.0;
        let terms = most_terms(f.len(), exponent);
        if terms * (PER_TERM + words) < time_by_squares(f.len(), &largest, exponent) {
            let _room = limits.room(self.bytes_by_binomials(terms, words, &packing))?;
            let power = self.power_by_binomials(f, exponent as usize, &packing, limits)?;
            return self.assemble(self.packing_of(&power), power.monomials, power.coefficients);
        }
        let mut power = f.clone();
        for place in (0..63 - exponent.leading_zeros()).rev() {
            power = self.multiply(&power, &power, limits)?;
            if exponent >> place & 1 == 1 {
                power = self.multiply(&power, f, limits)?;
            }
        }
        Ok(power)
    }

    /// How many bytes a power takes by the binomial theorem. While the terms are put in order, each one
    /// is there about four times. Over a finite ring the coefficients don't get longer.
    fn bytes_by_binomials(&self, terms: f64, words: f64, packing: &Packing) -> usize {
        let words = if self.base().characteristic().is_zero() { words } else { 0.0 };
        let monomial_and_number = 8 * packing.words() + size_of::<R::Element>();
        (4.0 * terms * (monomial_and_number as f64 + 8.0 * words)) as usize
    }

    /// A power of at most one term, or the power 0 or 1 of anything.
    fn power_of_term(
        &self,
        f: &MPoly<R::Element>,
        exponent: u64,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let [coefficient] = &f.coefficients[..] else {
            return Ok(if exponent == 0 { self.one() } else { f.clone() });
        };
        let power = self.base().power_within(coefficient, exponent, limits)?;
        if self.base().is_zero(&power) {
            return Ok(self.zero());
        }
        let mut fields = self.packing_of(f).largest(&f.monomials);
        for field in &mut fields {
            *field = field.checked_mul(exponent).ok_or_else(too_large)?;
        }
        let packing =
            Packing::for_number(self.fields(), fields.iter().copied().max().unwrap_or(0))?;
        let mut monomials = Vec::new();
        packing.pack(&fields, &mut monomials);
        self.assemble(packing, monomials, vec![power])
    }

    /// A power by the binomial theorem. The last term has simple powers, and those of the last k terms
    /// give those of the last k + 1 terms. Hardly more terms are made than the answer has, because all
    /// powers that are needed for one step have together as many terms as the highest one after it.
    fn power_by_binomials(
        &self,
        f: &MPoly<R::Element>,
        exponent: usize,
        packing: &Packing,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let powers_of_term = |i: usize| -> Result<Vec<_>> {
            let monomials = f.monomials[i * f.words..][..f.words].to_vec();
            let term = MPoly { monomials, coefficients: vec![f.coefficients[i].clone()], ..*f };
            (0..=exponent).map(|e| self.power_of_term(&term, e as u64, limits)).collect()
        };
        let mut powers = powers_of_term(f.len() - 1)?;
        for i in (0..f.len() - 1).rev() {
            let of_term = powers_of_term(i)?;
            let first = if i == 0 { exponent } else { 0 };
            let sum = |e| self.binomial(&of_term, &powers, e, packing, limits);
            powers = (first..=exponent).map(sum).collect::<Result<_>>()?;
        }
        Ok(powers.swap_remove(powers.len() - 1))
    }

    /// The power of a sum, given the powers of a term and those of the rest.
    fn binomial(
        &self,
        of_term: &[MPoly<R::Element>],
        of_rest: &[MPoly<R::Element>],
        exponent: usize,
        packing: &Packing,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let (mut monomials, mut coefficients) = (Vec::new(), Vec::new());
        let mut times = Integer::ONE;
        for e in (0..=exponent).rev() {
            limits.check()?;
            if let [number] = &of_term[e].coefficients[..] {
                let number = self.base().mul(number, &self.base().integer(&times));
                let term = MPoly { coefficients: vec![number], ..of_term[e].clone() };
                let part = self.multiply_by_term(&term, &of_rest[exponent - e], packing, limits)?;
                monomials.extend_from_slice(&self.repacked(&part, packing));
                coefficients.extend(part.coefficients);
            }
            times = (times * e as i64).exact_quotient(&Integer::from(exponent - e + 1));
        }
        Ok(self.collect(*packing, &monomials, coefficients))
    }
}
