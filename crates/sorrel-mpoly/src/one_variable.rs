//! Division with respect to one variable. The coefficients are polynomials in the other ones.

use crate::Multivariate;
use crate::divide::Pair;
use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Error, Limits, Result};
use sorrel_ring::Ring;
use std::collections::BTreeMap;

/// The coefficients of a polynomial by the exponents of one variable, without zeros.
type Parts<E> = BTreeMap<u64, MPoly<E>>;

impl<R: Multivariate> MPolyRing<R> {
    /// Long division with respect to the variable with this number. It goes on for as long as the highest
    /// coefficient can be divided, so the remainder can have a higher degree than `b` when it stops early.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// // x^2 + x*y divided by x + y, and by 2*x
    /// let f = ring.from_terms([([2, 0], 1.into()), ([1, 1], 1.into())]).unwrap();
    /// let g = ring.from_terms([([1, 0], 1.into()), ([0, 1], 1.into())]).unwrap();
    /// let (quotient, rest) = ring.div_rem_partly(&f, &g, 0, &Limits::none()).unwrap();
    /// assert_eq!([ring.text(&quotient), ring.text(&rest)], ["x", "0"]);
    /// let twice = ring.from_terms([([1, 0], 2.into())]).unwrap();
    /// let (quotient, rest) = ring.div_rem_partly(&f, &twice, 0, &Limits::none()).unwrap();
    /// assert_eq!([ring.text(&quotient), ring.text(&rest)], ["0", "x**2 + x*y"]);
    /// ```
    pub fn div_rem_partly(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        i: usize,
        limits: &Limits,
    ) -> Result<Pair<R::Element>> {
        let (mut rest, divisor) = (self.parts_in(a, i)?, self.parts_in(b, i)?);
        let (degree, top) = divisor.last_key_value().ok_or(Error::DivisionByZero)?;
        let mut quotient = Parts::new();
        while let Some((e, highest)) = rest.last_key_value()
            && let Some(shift) = e.checked_sub(*degree)
        {
            let factor = match self.divide_exactly(highest, top, limits) {
                Err(Error::NotInvertible(_)) => break,
                factor => factor?,
            };
            self.subtract_multiple(&mut rest, &divisor, &factor, shift, limits)?;
            quotient.insert(shift, factor);
        }
        Ok((self.join_parts(&quotient, i)?, self.join_parts(&rest, i)?))
    }

    /// Division with respect to one variable after `a` was multiplied with a power of the highest
    /// coefficient of `b`, so that it always works: `top^(deg a - deg b + 1) * a = quotient * b + rest`.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// // x^2 + 1 divided by y*x + 1: y^2 (x^2 + 1) = (y*x - 1) (y*x + 1) + y^2 + 1
    /// let f = ring.from_terms([([2, 0], 1.into()), ([0, 0], 1.into())]).unwrap();
    /// let g = ring.from_terms([([1, 1], 1.into()), ([0, 0], 1.into())]).unwrap();
    /// let (quotient, rest) = ring.pseudo_div_rem(&f, &g, 0, &Limits::none()).unwrap();
    /// assert_eq!([ring.text(&quotient), ring.text(&rest)], ["x*y - 1", "y**2 + 1"]);
    /// ```
    pub fn pseudo_div_rem(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        i: usize,
        limits: &Limits,
    ) -> Result<Pair<R::Element>> {
        let (mut rest, divisor) = (self.parts_in(a, i)?, self.parts_in(b, i)?);
        let (degree, top) = divisor.last_key_value().ok_or(Error::DivisionByZero)?;
        // How often the highest coefficient of b still has to be multiplied in.
        let mut left = rest.last_key_value().map_or(0, |(e, _)| (e + 1).saturating_sub(*degree));
        let mut quotient = Parts::new();
        while let Some((e, factor)) = rest.last_key_value()
            && let Some(shift) = e.checked_sub(*degree)
        {
            let factor = factor.clone();
            self.multiply_all([&mut rest, &mut quotient], top, limits)?;
            self.subtract_multiple(&mut rest, &divisor, &factor, shift, limits)?;
            quotient.insert(shift, factor);
            left -= 1;
        }
        let missing = self.power_within(top, left, limits)?;
        self.multiply_all([&mut rest, &mut quotient], &missing, limits)?;
        Ok((self.join_parts(&quotient, i)?, self.join_parts(&rest, i)?))
    }

    /// Multiplies all coefficients of two polynomials with a factor.
    fn multiply_all(
        &self,
        both: [&mut Parts<R::Element>; 2],
        factor: &MPoly<R::Element>,
        limits: &Limits,
    ) -> Result<()> {
        for part in both.into_iter().flat_map(BTreeMap::values_mut) {
            *part = self.multiply(part, factor, limits)?;
        }
        Ok(())
    }

    /// Takes the divisor times a factor and a power of the variable off the rest.
    fn subtract_multiple(
        &self,
        rest: &mut Parts<R::Element>,
        divisor: &Parts<R::Element>,
        factor: &MPoly<R::Element>,
        shift: u64,
        limits: &Limits,
    ) -> Result<()> {
        for (e, c) in divisor {
            let product = self.multiply(c, factor, limits)?;
            let part = rest.entry(e + shift).or_insert_with(|| self.zero());
            *part = self.sub(part, &product);
        }
        rest.retain(|_, part| !part.is_empty());
        Ok(())
    }

    fn parts_in(&self, f: &MPoly<R::Element>, i: usize) -> Result<Parts<R::Element>> {
        Ok(self.coefficients_in(f, i)?.into_iter().collect())
    }

    fn join_parts(&self, parts: &Parts<R::Element>, i: usize) -> Result<MPoly<R::Element>> {
        let terms = parts.iter().flat_map(|(e, part)| {
            self.terms(part).map(move |(mut exponents, c)| {
                exponents[i] = *e;
                (exponents, c.clone())
            })
        });
        self.from_terms(terms)
    }
}
