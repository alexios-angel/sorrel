//! Derivatives, contents, and other small things.

use crate::ring::{Poly, PolyRing};
use sorrel_base::{Limits, Result, unlimited};
use sorrel_int::Integer;
use sorrel_ring::{Field, Integers, Ring, ZZ};

impl<R: Ring> PolyRing<R> {
    /// The derivative.
    ///
    /// ```
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// assert_eq!(ring.derivative(&ring.from_integers([5, 3, 1])), ring.from_integers([3, 2]));
    /// ```
    pub fn derivative(&self, f: &[R::Element]) -> Poly<R> {
        let base = self.base();
        let term = |(i, c): (usize, &R::Element)| base.mul(&base.integer(&Integer::from(i)), c);
        self.trim(f.iter().enumerate().skip(1).map(term).collect())
    }

    /// Every coefficient times `a`.
    pub fn scaled(&self, f: &[R::Element], a: &R::Element) -> Poly<R> {
        let mut out = f.to_vec();
        self.base().scale(&mut out, a);
        self.trim(out)
    }

    /// The polynomial times a power of the variable.
    ///
    /// ```
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// assert_eq!(ring.moved_up(&ring.from_integers([3]), 2), ring.from_integers([0, 0, 3]));
    /// ```
    pub fn moved_up(&self, f: &[R::Element], places: usize) -> Poly<R> {
        let mut out = vec![self.base().zero(); if f.is_empty() { 0 } else { places }];
        out.extend_from_slice(f);
        out
    }

    /// The value at a point.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let f = ring.from_integers([1, 0, 1]);
    /// assert_eq!(ring.value(&f, &Integer::from(3)), Integer::from(10));
    /// ```
    pub fn value(&self, f: &[R::Element], at: &R::Element) -> R::Element {
        let values = unlimited(self.base().values(f, std::slice::from_ref(at), &Limits::none()));
        values.into_iter().next().unwrap_or_else(|| self.base().zero())
    }

    /// `f(g)`.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let (f, g) = (ring.from_integers([1, 0, 1]), ring.from_integers([1, 1]));
    /// assert_eq!(ring.compose(&f, &g, &Limits::none()), Ok(ring.from_integers([2, 2, 1])));
    /// ```
    pub fn compose(&self, f: &[R::Element], g: &[R::Element], limits: &Limits) -> Result<Poly<R>> {
        // Halves of f, so that most products have factors of about the same length.
        if f.len() <= 4 {
            let mut sum = self.zero();
            for c in f.iter().rev() {
                sum = self.add(&self.multiply(&sum, g, limits)?, &self.constant(c.clone()));
            }
            return Ok(sum);
        }
        let half = (f.len() / 2).next_power_of_two();
        let half = if half >= f.len() { half / 2 } else { half };
        let high = self.compose(&f[half..], g, limits)?;
        let low = self.compose(&f[..half], g, limits)?;
        let power = self.power_within(&g.to_vec(), half as u64, limits)?;
        Ok(self.add(&self.multiply(&high, &power, limits)?, &low))
    }
}

impl<R: Ring> PolyRing<R> {
    /// `f(x + a)`.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let f = ring.from_integers([0, 0, 1]);
    /// assert_eq!(ring.shift(&f, &3.into(), &Limits::none()), Ok(ring.from_integers([9, 6, 1])));
    /// ```
    pub fn shift(&self, f: &[R::Element], a: &R::Element, limits: &Limits) -> Result<Poly<R>> {
        self.compose(f, &[a.clone(), self.base().one()], limits)
    }

    /// `q^n * f(p / q)`, where n is the degree of f.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// // f = x^2 - 2 at (x + 1) / (x - 1): (x + 1)^2 - 2 (x - 1)^2
    /// let [f, p, q] = [[-2, 0, 1], [1, 1, 0], [-1, 1, 0]].map(|f| ring.from_integers(f));
    /// let result = ring.transform(&f, &p, &q, &Limits::none());
    /// assert_eq!(result, Ok(ring.from_integers([-1, 6, -1])));
    /// ```
    pub fn transform(
        &self,
        f: &[R::Element],
        p: &[R::Element],
        q: &[R::Element],
        limits: &Limits,
    ) -> Result<Poly<R>> {
        let (mut sum, mut power) = (self.zero(), self.one());
        for c in f.iter().rev() {
            sum = self.add(&self.multiply(&sum, p, limits)?, &self.scaled(&power, c));
            power = self.multiply(&power, q, limits)?;
        }
        Ok(sum)
    }
}

impl<F: Field> PolyRing<F> {
    /// The polynomial divided by its highest coefficient.
    ///
    /// ```
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::PrimeField;
    /// let ring = PolyRing::new(PrimeField::new(7).unwrap(), "x");
    /// assert_eq!(ring.monic(&[1, 2]), [4, 1]);
    /// ```
    pub fn monic(&self, f: &[F::Element]) -> Poly<F> {
        match f.last().map(|top| self.base().inverse(top)) {
            Some(Ok(unit)) => self.scaled(f, &unit),
            _ => Vec::new(),
        }
    }
}

impl PolyRing<Integers> {
    /// The greatest common divisor of all coefficients.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// assert_eq!(ring.content(&ring.from_integers([4, -6])), Integer::from(2));
    /// ```
    #[must_use]
    pub fn content(&self, f: &[Integer]) -> Integer {
        let mut common = Integer::ZERO;
        for c in f {
            if common.is_one() {
                break;
            }
            common = common.gcd(c);
        }
        common
    }

    /// The content, with the sign of the highest coefficient, and the polynomial divided by it.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let (content, f) = ring.primitive_part(&ring.from_integers([4, -6]));
    /// assert_eq!((content, f), (Integer::from(-2), ring.from_integers([-2, 3])));
    /// ```
    #[must_use]
    pub fn primitive_part(&self, f: &[Integer]) -> (Integer, Vec<Integer>) {
        let content = self.content(f);
        let is_negative = f.last().is_some_and(Integer::is_negative);
        let content = if is_negative { -content } else { content };
        let rest = match content.is_one() {
            true => f.to_vec(),
            false => f.iter().map(|c| c.exact_quotient(&content)).collect(),
        };
        (content, rest)
    }
}

/// The remainders of a list modulo a word are needed everywhere below.
pub(crate) fn modulo(field: &sorrel_ring::PrimeField, list: &[Integer]) -> Vec<u64> {
    list.iter().map(|x| field.integer(x)).collect()
}

/// The smallest number that is at least the sum of the squares, for bounds.
pub(crate) fn squares(list: &[Integer]) -> Integer {
    ZZ.dot(list, list)
}
