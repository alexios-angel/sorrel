//! Division of polynomials.

use crate::ring::{Poly, PolyRing, not_a_multiple};
use sorrel_base::{Error, Limits, Result};
use sorrel_ring::Ring;

/// When the quotient and the divisor both have at least this many coefficients, products with the
/// inverse of the divisor are faster than the method that everybody learns in school.
const NEWTON: usize = 200;

/// A polynomial whose highest coefficient has an inverse, prepared for many divisions by it.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_poly::{PolyDivisor, PolyRing};
/// use sorrel_ring::{PrimeField, Ring};
/// let ring = PolyRing::new(PrimeField::new(7).unwrap(), "x");
/// let none = Limits::none();
/// let divisor = PolyDivisor::new(&ring, &ring.from_integers([1, 0, 1]), 5, &none).unwrap();
/// let x = ring.generator();
/// assert_eq!(divisor.power(&ring, &x, &2.into(), &none), Ok(ring.from_integers([-1])));
/// ```
#[derive(Clone, Debug)]
pub struct PolyDivisor<R: Ring> {
    divisor: Poly<R>,
    /// The inverse of the highest coefficient.
    unit: R::Element,
    /// The first coefficients of 1 / divisor, read from the highest coefficient on, as a power series. It is
    /// only there if long quotients are expected.
    inverse: Poly<R>,
}

impl<R: Ring> PolyDivisor<R> {
    /// Prepares a divisor. The numbers that it will divide have at most `most` coefficients; longer
    /// ones only take longer.
    pub fn new(
        ring: &PolyRing<R>,
        divisor: &[R::Element],
        most: usize,
        limits: &Limits,
    ) -> Result<PolyDivisor<R>> {
        let top = divisor.last().ok_or(Error::DivisionByZero)?;
        let unit = ring.base().inverse(top)?;
        let count = (most + 1).saturating_sub(divisor.len());
        let mut inverse = Vec::new();
        if count.min(divisor.len()) >= NEWTON {
            let backwards: Vec<_> = divisor.iter().rev().take(count).cloned().collect();
            inverse = ring.inverse_series(&backwards, count, limits)?;
        }
        Ok(PolyDivisor { divisor: divisor.to_vec(), unit, inverse })
    }

    /// The polynomial that divides.
    pub fn divisor(&self) -> &[R::Element] {
        &self.divisor
    }

    /// The quotient and the remainder.
    pub fn div_rem(
        &self,
        ring: &PolyRing<R>,
        a: &[R::Element],
        limits: &Limits,
    ) -> Result<(Poly<R>, Poly<R>)> {
        let count = (a.len() + 1).saturating_sub(self.divisor.len());
        let [quotient, rest] = if self.inverse.is_empty() || count < NEWTON {
            ring.base().div_polys(a, &self.divisor, &self.unit, limits)?
        } else {
            let quotient = self.long_quotient(ring, a, limits)?;
            let rest = self.rest(ring, a, &quotient, limits)?;
            [quotient, rest]
        };
        Ok((ring.trim(quotient), ring.trim(rest)))
    }

    /// The remainder.
    pub fn remainder(
        &self,
        ring: &PolyRing<R>,
        a: &[R::Element],
        limits: &Limits,
    ) -> Result<Poly<R>> {
        Ok(self.div_rem(ring, a, limits)?.1)
    }

    /// The highest coefficients of the product with the inverse, piece by piece if the inverse has too few.
    fn long_quotient(
        &self,
        ring: &PolyRing<R>,
        a: &[R::Element],
        limits: &Limits,
    ) -> Result<Poly<R>> {
        let (size, step) = (self.divisor.len(), self.inverse.len());
        let mut rest = a.to_vec();
        let mut pieces = Vec::new();
        let mut left = a.len() + 1 - size;
        while left > 0 {
            let count = left.min(step);
            let top: Vec<_> = rest.iter().rev().take(count).cloned().collect();
            let mut piece = ring.base().mul_polys(&top, &self.inverse[..count], limits)?;
            piece.truncate(count);
            piece.resize(count, ring.base().zero());
            piece.reverse();
            left -= count;
            if left > 0 {
                let part = rest.split_off(left);
                rest.extend(self.rest(ring, &part, &piece, limits)?);
            }
            pieces.push(piece);
        }
        Ok(pieces.into_iter().rev().flatten().collect())
    }

    /// `a - quotient * divisor`, of which only the coefficients below the degree of the divisor are left.
    fn rest(
        &self,
        ring: &PolyRing<R>,
        a: &[R::Element],
        quotient: &[R::Element],
        limits: &Limits,
    ) -> Result<Poly<R>> {
        let base = ring.base();
        let count = self.divisor.len() - 1;
        let low = &quotient[..quotient.len().min(count)];
        let product = base.mul_polys(low, &self.divisor[..count], limits)?;
        Ok(a[..count].iter().zip(&product).map(|(a, b)| base.sub(a, b)).collect())
    }

    /// `a` to a power, modulo the divisor.
    pub fn power(
        &self,
        ring: &PolyRing<R>,
        a: &[R::Element],
        exponent: &sorrel_int::Integer,
        limits: &Limits,
    ) -> Result<Poly<R>> {
        if exponent.is_negative() {
            return Err(Error::invalid("a power modulo a polynomial needs an exponent from 0 on"));
        }
        let a = self.remainder(ring, a, limits)?;
        let mut power = self.remainder(ring, &ring.one(), limits)?;
        for place in (0..exponent.bits()).rev() {
            limits.check()?;
            power = self.remainder(ring, &ring.multiply(&power, &power, limits)?, limits)?;
            if exponent.bit(place) {
                power = self.remainder(ring, &ring.multiply(&power, &a, limits)?, limits)?;
            }
        }
        Ok(power)
    }
}

impl<R: Ring> PolyRing<R> {
    /// Quotient and remainder for a divisor whose highest coefficient has an inverse.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let (f, g) = (ring.from_integers([5, 0, 1]), ring.from_integers([1, 1]));
    /// let (quotient, rest) = ring.div_rem_by_unit(&f, &g, &Limits::none()).unwrap();
    /// assert_eq!((quotient, rest), (ring.from_integers([-1, 1]), ring.from_integers([6])));
    /// ```
    pub fn div_rem_by_unit(
        &self,
        a: &[R::Element],
        b: &[R::Element],
        limits: &Limits,
    ) -> Result<(Poly<R>, Poly<R>)> {
        if b.len() < NEWTON || a.len() < b.len() + NEWTON {
            let unit = self.base().inverse(b.last().ok_or(Error::DivisionByZero)?)?;
            let [quotient, rest] = self.base().div_polys(a, b, &unit, limits)?;
            return Ok((self.trim(quotient), self.trim(rest)));
        }
        PolyDivisor::new(self, b, a.len(), limits)?.div_rem(self, a, limits)
    }

    /// The first coefficients of 1 / f as a power series, for an `f` whose constant coefficient has an
    /// inverse (Newton's method: each step doubles the number of coefficients that are right).
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let inverse = ring.inverse_series(&ring.from_integers([1, -1]), 4, &Limits::none());
    /// assert_eq!(inverse, Ok(ring.from_integers([1, 1, 1, 1])));
    /// ```
    pub fn inverse_series(
        &self,
        f: &[R::Element],
        count: usize,
        limits: &Limits,
    ) -> Result<Poly<R>> {
        let base = self.base();
        let first = f.first().ok_or(Error::DivisionByZero)?;
        let mut inverse = vec![base.inverse(first)?];
        let mut sizes = vec![count];
        while let Some(&size @ 2..) = sizes.last() {
            sizes.push(size.div_ceil(2));
        }
        for &size in sizes.iter().rev().skip(1) {
            limits.check()?;
            // inverse * f = 1 + error * x^known, and the new coefficients are -inverse * error.
            let known = inverse.len();
            let product = base.mul_polys(&f[..f.len().min(size)], &inverse, limits)?;
            let error = &product[known.min(product.len())..product.len().min(size)];
            let mut more = base.mul_polys(error, &inverse, limits)?;
            more.resize(size - known, base.zero());
            inverse.extend(more.iter().map(|x| base.negate(x)));
        }
        inverse.truncate(count);
        Ok(inverse)
    }

    /// The quotient, or an error if there is a remainder. The highest coefficient of `b` needs no
    /// inverse, as long as every step can be done.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let (f, g) = (ring.from_integers([2, 4]), ring.from_integers([1, 2]));
    /// assert_eq!(ring.divide_exactly(&f, &g, &Limits::none()), Ok(ring.from_integers([2])));
    /// assert!(ring.divide_exactly(&g, &f, &Limits::none()).is_err());
    /// ```
    pub fn divide_exactly(
        &self,
        a: &[R::Element],
        b: &[R::Element],
        limits: &Limits,
    ) -> Result<Poly<R>> {
        let top = b.last().ok_or(Error::DivisionByZero)?;
        if self.base().inverse(top).is_ok() {
            let (quotient, rest) = self.div_rem_by_unit(a, b, limits)?;
            return if rest.is_empty() { Ok(quotient) } else { Err(not_a_multiple()) };
        }
        let (quotient, rest) = self.div_rem_partly(a, b, limits)?;
        if rest.is_empty() { Ok(quotient) } else { Err(not_a_multiple()) }
    }

    /// Division that goes on for as long as the highest coefficient can be divided. The remainder can
    /// have a higher degree than `b`, when it stops early.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let (f, g) = (ring.from_integers([1, 0, 4]), ring.from_integers([1, 2]));
    /// let (quotient, rest) = ring.div_rem_partly(&f, &g, &Limits::none()).unwrap();
    /// assert_eq!((quotient, rest), (ring.from_integers([-1, 2]), ring.from_integers([2])));
    /// ```
    pub fn div_rem_partly(
        &self,
        a: &[R::Element],
        b: &[R::Element],
        limits: &Limits,
    ) -> Result<(Poly<R>, Poly<R>)> {
        let base = self.base();
        let top = b.last().ok_or(Error::DivisionByZero)?;
        let mut rest = a.to_vec();
        let count = (a.len() + 1).saturating_sub(b.len());
        let mut quotient = vec![base.zero(); count];
        for place in (0..count).rev() {
            limits.check()?;
            let Some(highest) = rest.get(place + b.len() - 1) else { continue };
            let Ok(factor) = base.divide(highest, top) else { break };
            base.add_multiple(&mut rest[place..], &base.negate(&factor), b);
            rest.truncate(place + b.len() - 1);
            quotient[place] = factor;
        }
        Ok((self.trim(quotient), self.trim(rest)))
    }

    /// Division after `a` was multiplied with a power of the highest coefficient of `b`, so that it
    /// always works: `top^(deg a - deg b + 1) * a = quotient * b + rest`.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let (f, g) = (ring.from_integers([1, 0, 1]), ring.from_integers([1, 2]));
    /// let (quotient, rest) = ring.pseudo_div_rem(&f, &g, &Limits::none()).unwrap();
    /// assert_eq!((quotient, rest), (ring.from_integers([-1, 2]), ring.from_integers([5])));
    /// ```
    pub fn pseudo_div_rem(
        &self,
        a: &[R::Element],
        b: &[R::Element],
        limits: &Limits,
    ) -> Result<(Poly<R>, Poly<R>)> {
        let base = self.base();
        let top = b.last().ok_or(Error::DivisionByZero)?;
        let count = (a.len() + 1).saturating_sub(b.len());
        let (mut rest, mut quotient) = (a.to_vec(), vec![base.zero(); count]);
        for place in (0..count).rev() {
            limits.check()?;
            let factor = rest.pop().unwrap_or_else(|| base.zero());
            base.scale(&mut rest, top);
            base.scale(&mut quotient, top);
            base.add_multiple(&mut rest[place..], &base.negate(&factor), &b[..b.len() - 1]);
            quotient[place] = factor;
        }
        Ok((self.trim(quotient), self.trim(rest)))
    }
}
