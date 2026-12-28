//! What each ring of coefficients does in its own way.

use crate::exact;
use crate::ranges::{self, Key, Product, Terms};
use crate::ring::{MPoly, MPolyRing};
use crate::sums::{LongSums, ResidueSums, RingSums, WordSums};
use sorrel_base::{Error, Limits, Result};
use sorrel_finite::{PolyResidues, SmallField};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::{Coefficients, PolyRing};
use sorrel_ring::{
    Field, Integers, Kind, LongPrimeField, LongResiduesModN, PrimeField, Rationals, Residues,
    ResiduesModN, Ring, ZZ, common_denominator,
};

/// An integer with more bits than this takes so long to multiply that the limits have to be asked then.
const LONG: usize = 1 << 12;

/// A ring that can have polynomials in several variables over it.
///
/// Everything here has a version that is right for every ring, so a new ring only needs the line
/// `impl Multivariate for NewRing {}`. A ring replaces a function where a benchmark shows that this pays.
pub trait Multivariate: Ring {
    /// Whether this is a domain, in which a product is only 0 when one of its factors is. Then the largest
    /// exponents of a quotient are known before it is computed.
    const IS_DOMAIN: bool = false;

    /// The product of two polynomials, of which the first one has no more terms than the second one. When
    /// there is a number of cells, all keys of the product are below it.
    fn mul_terms<K: Key>(
        &self,
        a: Terms<'_, K, Self::Element>,
        b: Terms<'_, K, Self::Element>,
        cells: Option<usize>,
        limits: &Limits,
    ) -> Result<Product<K, Self::Element>> {
        // Lists are multiplied with Karatsuba's method at worst, and that saves about this much.
        if a.is_dense(&b, cells, |cells| 4 * cells.isqrt()) {
            return by_lists(self, a, b, limits);
        }
        let sums = RingSums { ring: self, limits: Some(limits) };
        multiply_with(&sums, a, b, cells, limits)
    }

    /// The quotient of two coefficients, if there is one. The second one is not 0.
    fn quotient(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        limits: &Limits,
    ) -> Result<Option<Self::Element>> {
        match self.divide_within(a, b, limits) {
            Err(Error::NotInvertible(_)) => Ok(None),
            quotient => quotient.map(Some),
        }
    }

    /// The polynomial whose product with `b` is `a`, or an error if there is none. None of them is 0.
    fn divide_polys(
        ring: &MPolyRing<Self>,
        a: &MPoly<Self::Element>,
        b: &MPoly<Self::Element>,
        limits: &Limits,
    ) -> Result<MPoly<Self::Element>> {
        ring.divide_only_by_heap(a, b, limits)
    }

    /// A power, or an error if a degree gets as large as 2^63.
    fn power_poly(
        ring: &MPolyRing<Self>,
        f: &MPoly<Self::Element>,
        exponent: u64,
        limits: &Limits,
    ) -> Result<MPoly<Self::Element>> {
        ring.raise(f, exponent, limits)
    }
}

/// The product of two polynomials whose coefficients are references.
fn multiply_with<'a, R: Ring, K: Key>(
    sums: &RingSums<'a, R>,
    a: Terms<'a, K, R::Element>,
    b: Terms<'a, K, R::Element>,
    cells: Option<usize>,
    limits: &Limits,
) -> Result<Product<K, R::Element>> {
    let (of_a, of_b): (Vec<_>, Vec<_>) = (a.numbers.iter().collect(), b.numbers.iter().collect());
    ranges::multiply(sums, a.with(&of_a), b.with(&of_b), cells, limits)
}

/// The product by way of polynomials in one variable, whose coefficients are all cells (Kronecker, 1882).
fn by_lists<R: Ring, K: Key>(
    ring: &R,
    a: Terms<K, R::Element>,
    b: Terms<K, R::Element>,
    limits: &Limits,
) -> Result<Product<K, R::Element>> {
    let size = |terms: &Terms<K, R::Element>| terms.keys[0].to_wide() as usize + 1;
    let bytes = (size(&a) + size(&b)).saturating_mul(2 * size_of::<R::Element>());
    let _room = limits.room(bytes)?;
    let list = |terms: &Terms<K, R::Element>| {
        let mut list = vec![ring.zero(); size(terms)];
        for (key, number) in terms.keys.iter().zip(terms.numbers) {
            list[key.to_wide() as usize] = number.clone();
        }
        list
    };
    let product = ring.mul_polys(&list(&a), &list(&b), limits)?;
    let cells = product.into_iter().enumerate().rev().filter(|(_, number)| !ring.is_zero(number));
    Ok(cells.map(|(place, number)| (K::from_wide(place as u128), number)).unzip())
}

impl Multivariate for Integers {
    const IS_DOMAIN: bool = true;

    fn mul_terms<K: Key>(
        &self,
        a: Terms<'_, K, Integer>,
        b: Terms<'_, K, Integer>,
        cells: Option<usize>,
        limits: &Limits,
    ) -> Result<Product<K, Integer>> {
        let bits = [a, b].map(|f| f.numbers.iter().map(Integer::bits).max().unwrap_or(0));
        if a.is_dense(&b, cells, |_| 200) {
            return by_lists(self, a, b, limits);
        }
        let words = |f: Terms<K, Integer>| f.numbers.iter().map(Integer::to_i64).collect();
        let (of_a, of_b): (Option<Vec<i64>>, Option<Vec<i64>>) = (words(a), words(b));
        if let (Some(of_a), Some(of_b)) = (of_a, of_b) {
            let (a, b) = (a.with(&of_a), b.with(&of_b));
            // Each row has at most one product for a sum.
            let bits = bits[0] + bits[1] + (usize::BITS - a.keys.len().leading_zeros()) as usize;
            return match bits {
                0..=127 => ranges::multiply(&WordSums, a, b, cells, limits),
                _ => ranges::multiply(&LongSums, a, b, cells, limits),
            };
        }
        let is_long = bits[0].max(bits[1]) > LONG;
        let sums = RingSums { ring: self, limits: is_long.then_some(limits) };
        multiply_with(&sums, a, b, cells, limits)
    }

    fn quotient(&self, a: &Integer, b: &Integer, _: &Limits) -> Result<Option<Integer>> {
        Ok(a.checked_quotient(b))
    }

    fn divide_polys(
        ring: &MPolyRing<Integers>,
        a: &MPoly<Integer>,
        b: &MPoly<Integer>,
        limits: &Limits,
    ) -> Result<MPoly<Integer>> {
        match exact::quotient_of_integers(ring, a, b, limits)? {
            Some(quotient) => Ok(quotient),
            None => ring.divide_only_by_heap(a, b, limits),
        }
    }
}

impl Multivariate for Rationals {
    const IS_DOMAIN: bool = true;

    /// A product of integers after the denominators have been taken out.
    fn mul_terms<K: Key>(
        &self,
        a: Terms<'_, K, Fraction>,
        b: Terms<'_, K, Fraction>,
        cells: Option<usize>,
        limits: &Limits,
    ) -> Result<Product<K, Fraction>> {
        let [(of_a, below_a), (of_b, below_b)] = [a, b].map(|f| common_denominator(f.numbers));
        let (keys, product) = ZZ.mul_terms(a.with(&of_a), b.with(&of_b), cells, limits)?;
        let below = below_a * below_b;
        let over = |x| Fraction::new(x, below.clone());
        Ok((keys, product.into_iter().map(over).collect::<Result<_>>()?))
    }

    fn divide_polys(
        ring: &MPolyRing<Rationals>,
        a: &MPoly<Fraction>,
        b: &MPoly<Fraction>,
        limits: &Limits,
    ) -> Result<MPoly<Fraction>> {
        ring.divide_numerators(a, b, limits)
    }

    fn power_poly(
        ring: &MPolyRing<Rationals>,
        f: &MPoly<Fraction>,
        exponent: u64,
        limits: &Limits,
    ) -> Result<MPoly<Fraction>> {
        ring.raise_numerators(f, exponent, limits)
    }
}

/// The product of two polynomials modulo a word.
fn mul_residues<T: Kind, K: Key>(
    ring: &Residues<T>,
    a: Terms<K, u64>,
    b: Terms<K, u64>,
    cells: Option<usize>,
    limits: &Limits,
) -> Result<Product<K, u64>> {
    if a.is_dense(&b, cells, |_| 100) {
        return by_lists(ring, a, b, limits);
    }
    ranges::multiply(&ResidueSums::new(ring.modulus()), a, b, cells, limits)
}

impl Multivariate for ResiduesModN {
    fn mul_terms<K: Key>(
        &self,
        a: Terms<'_, K, u64>,
        b: Terms<'_, K, u64>,
        cells: Option<usize>,
        limits: &Limits,
    ) -> Result<Product<K, u64>> {
        mul_residues(self, a, b, cells, limits)
    }
}

impl Multivariate for PrimeField {
    const IS_DOMAIN: bool = true;

    fn mul_terms<K: Key>(
        &self,
        a: Terms<'_, K, u64>,
        b: Terms<'_, K, u64>,
        cells: Option<usize>,
        limits: &Limits,
    ) -> Result<Product<K, u64>> {
        mul_residues(self, a, b, cells, limits)
    }

    fn divide_polys(
        ring: &MPolyRing<PrimeField>,
        a: &MPoly<u64>,
        b: &MPoly<u64>,
        limits: &Limits,
    ) -> Result<MPoly<u64>> {
        match exact::quotient_of_residues(ring, a, b, limits)? {
            Some(quotient) => Ok(quotient),
            None => ring.divide_only_by_heap(a, b, limits),
        }
    }
}

impl Multivariate for LongResiduesModN {}
impl Multivariate for LongPrimeField {
    const IS_DOMAIN: bool = true;
}
impl Multivariate for SmallField {
    const IS_DOMAIN: bool = true;
}
impl<F: Field + Coefficients, T: Kind> Multivariate for PolyResidues<F, T> {}
impl<R: Ring> Multivariate for PolyRing<R> {}
impl<R: Multivariate> Multivariate for MPolyRing<R> {
    const IS_DOMAIN: bool = R::IS_DOMAIN;
}
