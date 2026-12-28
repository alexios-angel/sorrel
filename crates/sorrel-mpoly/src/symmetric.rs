//! Symmetric polynomials, which stay the same when variables change places.

use crate::Multivariate;
use crate::divide::Pair;
use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Error, Limits, Result, Stop};
use sorrel_ring::Ring;

impl<R: Multivariate> MPolyRing<R> {
    /// The elementary symmetric polynomial of this degree: the sum of all products of so many different
    /// variables.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y", "z"], Order::Lex).unwrap();
    /// let f = ring.symmetric_poly(2, &Limits::none()).unwrap();
    /// assert_eq!(ring.text(&f), "x*y + x*z + y*z");
    /// ```
    pub fn symmetric_poly(&self, degree: usize, limits: &Limits) -> Result<MPoly<R::Element>> {
        let count = self.variables().len();
        if degree > count {
            return Ok(self.constant(self.base().zero()));
        }
        // The number of terms is a binomial coefficient, and each of these is one, too.
        let terms = (0..degree).try_fold(1usize, |n, i| Some(n.checked_mul(count - i)? / (i + 1)));
        let bytes = terms.and_then(|n| n.checked_mul(count * 16 + 64));
        let _room = limits.room(bytes.ok_or(Error::Stopped(Stop::Memory))?)?;
        let mut chosen: Vec<u64> = (0..count).map(|i| u64::from(i < degree)).collect();
        let mut terms = vec![(chosen.clone(), self.base().one())];
        while next_choice(&mut chosen) {
            limits.check()?;
            terms.push((chosen.clone(), self.base().one()));
        }
        self.from_terms(terms)
    }

    /// Writes a polynomial with elementary symmetric polynomials: the polynomial p and the rest r such that
    /// `f` is r plus p with [`MPolyRing::symmetric_poly`] of degree i + 1 in the place of variable i. The
    /// rest is 0 exactly when `f` is symmetric. It has no term whose exponents never rise, and this makes
    /// p and r unique.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([2, 0], 1.into()), ([0, 2], 1.into())]).unwrap();
    /// let (p, rest) = ring.symmetrize(&f, &Limits::none()).unwrap();
    /// assert_eq!([ring.text(&p), ring.text(&rest)], ["x**2 - 2*y", "0"]);
    /// ```
    pub fn symmetrize(&self, f: &MPoly<R::Element>, limits: &Limits) -> Result<Pair<R::Element>> {
        let mut known = vec![None; self.variables().len()];
        let (mut terms, mut rest) = (Vec::new(), f.clone());
        // The exponents of the highest term of a symmetric polynomial never rise, and there is a product
        // of elementary ones with the same highest term. So this takes away one such term after the other.
        loop {
            let falling = self.terms(&rest).find(|(e, _)| e.is_sorted_by(|a, b| a >= b));
            let Some((mut exponents, c)) = falling.map(|(e, c)| (e, c.clone())) else { break };
            (1..exponents.len()).for_each(|i| exponents[i - 1] -= exponents[i]);
            let powers = self.symmetric_powers(&exponents, &mut known, limits)?;
            let product = self.multiply(&self.constant(c.clone()), &powers, limits)?;
            rest = self.sub(&rest, &product);
            terms.push((exponents, c));
        }
        Ok((self.from_terms(terms)?, rest))
    }

    /// The product of powers of the elementary symmetric polynomials. Those that were needed before are
    /// known.
    fn symmetric_powers(
        &self,
        exponents: &[u64],
        known: &mut [Option<MPoly<R::Element>>],
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let mut product = self.one();
        for (i, &e) in exponents.iter().enumerate().filter(|(_, e)| **e > 0) {
            let factor = match &mut known[i] {
                Some(factor) => factor,
                place => place.insert(self.symmetric_poly(i + 1, limits)?),
            };
            product = self.multiply(&product, &self.power_within(factor, e, limits)?, limits)?;
        }
        Ok(product)
    }
}

/// Goes on to the next lower choice of the same size, or says that this was the last one.
fn next_choice(chosen: &mut [u64]) -> bool {
    // The last chosen place that can move by one, and all chosen ones behind it move back to it.
    let Some(place) = (1..chosen.len()).rev().find(|&i| chosen[i - 1] > chosen[i]) else {
        return false;
    };
    chosen.swap(place - 1, place);
    let behind = chosen[place + 1..].iter().filter(|&&c| c == 1).count();
    chosen[place + 1..].iter_mut().enumerate().for_each(|(i, c)| *c = u64::from(i < behind));
    true
}
