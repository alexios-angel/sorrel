//! The ring of polynomials over another ring.

use crate::gcd::Coefficients;
use sorrel_base::{Error, Limits, Result, unlimited};
use sorrel_int::Integer;
use sorrel_ring::{Domain, EuclideanDomain, Field, Ring, power_text, sum_text};
use std::sync::Arc;

/// A polynomial over a ring: its coefficients from the constant one on, without zeros at the end.
pub type Poly<R> = Vec<<R as Ring>::Element>;

/// The polynomials in one variable over a ring. An element is its list of coefficients, from the
/// constant one on, without zeros at the end.
///
/// ```
/// use sorrel_poly::PolyRing;
/// use sorrel_ring::{Ring, ZZ};
/// let ring = PolyRing::new(ZZ, "x");
/// let f = ring.from_integers([2, -2, 1]);
/// let g = ring.from_integers([2, 2, 1]);
/// assert_eq!(ring.text(&ring.mul(&f, &g)), "x**4 + 4");
/// ```
#[derive(Clone, PartialEq, Debug)]
pub struct PolyRing<R> {
    base: R,
    variable: Arc<str>,
}

impl<R: Ring> PolyRing<R> {
    /// The polynomials in a variable with this name.
    pub fn new(base: R, variable: &str) -> PolyRing<R> {
        PolyRing { base, variable: variable.into() }
    }

    /// The ring of the coefficients.
    #[inline]
    pub fn base(&self) -> &R {
        &self.base
    }

    /// The name of the variable.
    pub fn variable(&self) -> &str {
        &self.variable
    }

    /// The variable itself, as a polynomial.
    pub fn generator(&self) -> Poly<R> {
        self.trim(vec![self.base.zero(), self.base.one()])
    }

    /// The polynomial with these coefficients, from the constant one on.
    pub fn trim(&self, mut f: Poly<R>) -> Poly<R> {
        while f.last().is_some_and(|top| self.base.is_zero(top)) {
            f.pop();
        }
        f
    }

    /// The polynomial with these integers as coefficients, from the constant one on.
    ///
    /// ```
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::{PrimeField, Ring};
    /// let ring = PolyRing::new(PrimeField::new(7).unwrap(), "x");
    /// assert_eq!(ring.from_integers([9, 0, 7]), [2]);
    /// ```
    #[allow(clippy::wrong_self_convention)] // The ring is needed to know what the integers stand for.
    pub fn from_integers(
        &self,
        coefficients: impl IntoIterator<Item = impl Into<Integer>>,
    ) -> Poly<R> {
        let coefficients = coefficients.into_iter().map(|n| self.base.integer(&n.into()));
        self.trim(coefficients.collect())
    }

    /// The constant polynomial.
    pub fn constant(&self, a: R::Element) -> Poly<R> {
        self.trim(vec![a])
    }

    /// The product, or an error if a limit was reached.
    pub fn multiply(&self, a: &[R::Element], b: &[R::Element], limits: &Limits) -> Result<Poly<R>> {
        Ok(self.trim(self.base.mul_polys(a, b, limits)?))
    }

    /// Joins two lists of coefficients, where the shorter one goes on with zeros.
    fn join(
        &self,
        a: &[R::Element],
        b: &[R::Element],
        both: impl Fn(&R::Element, &R::Element) -> R::Element,
        only_b: impl Fn(&R::Element) -> R::Element,
    ) -> Poly<R> {
        let shared = a.len().min(b.len());
        let mut out: Vec<_> = a.iter().zip(b).map(|(a, b)| both(a, b)).collect();
        out.extend(a[shared..].iter().cloned());
        out.extend(b[shared..].iter().map(only_b));
        self.trim(out)
    }
}

impl<R: Ring> Ring for PolyRing<R> {
    type Element = Vec<R::Element>;

    fn zero(&self) -> Self::Element {
        Vec::new()
    }
    fn one(&self) -> Self::Element {
        self.constant(self.base.one())
    }
    fn integer(&self, n: &Integer) -> Self::Element {
        self.constant(self.base.integer(n))
    }
    fn is_zero(&self, a: &Self::Element) -> bool {
        a.is_empty()
    }
    fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        self.join(a, b, |a, b| self.base.add(a, b), Clone::clone)
    }
    fn sub(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        self.join(a, b, |a, b| self.base.sub(a, b), |b| self.base.negate(b))
    }
    fn negate(&self, a: &Self::Element) -> Self::Element {
        a.iter().map(|a| self.base.negate(a)).collect()
    }
    fn mul(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        unlimited(self.multiply(a, b, &Limits::none()))
    }
    fn divide(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        self.divide_exactly(a, b, &Limits::none())
    }
    fn mul_within(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        limits: &Limits,
    ) -> Result<Self::Element> {
        self.multiply(a, b, limits)
    }
    fn divide_within(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        limits: &Limits,
    ) -> Result<Self::Element> {
        self.divide_exactly(a, b, limits)
    }
    fn power_within(
        &self,
        f: &Self::Element,
        exponent: u64,
        limits: &Limits,
    ) -> Result<Self::Element> {
        if f.len() <= 1 {
            let constant = f.first().cloned().unwrap_or_else(|| self.base.zero());
            return Ok(self.constant(self.base.power_within(&constant, exponent, limits)?));
        }
        let size = (f.len() as u64).saturating_mul(exponent).saturating_mul(16);
        let _room = limits.room(usize::try_from(size).unwrap_or(usize::MAX))?;
        let mut power = self.one();
        for place in (0..64 - exponent.leading_zeros()).rev() {
            power = self.multiply(&power, &power, limits)?;
            if exponent >> place & 1 == 1 {
                power = self.multiply(&power, f, limits)?;
            }
        }
        Ok(power)
    }
    fn characteristic(&self) -> Integer {
        self.base.characteristic()
    }
    fn size(&self) -> Integer {
        // Only a ring in which 1 is 0 leaves nothing but the polynomial 0.
        Integer::from(self.base.is_zero(&self.base.one()))
    }
    fn text(&self, a: &Self::Element) -> String {
        let terms = a.iter().enumerate().rev().filter(|(_, c)| !self.base.is_zero(c));
        sum_text(terms.map(|(i, c)| (self.base.text(c), power_text(&self.variable, i))))
    }
}

impl<R: Domain> Domain for PolyRing<R> {}

impl<F: Coefficients + Field> EuclideanDomain for PolyRing<F> {
    fn div_rem(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        limits: &Limits,
    ) -> Result<(Self::Element, Self::Element)> {
        self.div_rem_by_unit(a, b, limits)
    }

    /// The highest coefficient of the common divisor is 1.
    fn extended_gcd(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        limits: &Limits,
    ) -> Result<[Self::Element; 3]> {
        self.base.extended_gcd_polys(a, b, limits)
    }
}

/// The error for a quotient that doesn't exist.
pub(crate) fn not_a_multiple() -> Error {
    Error::NotInvertible("the first polynomial is not a multiple of the second".into())
}
