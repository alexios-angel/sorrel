//! The traits.

use crate::lists;
use sorrel_base::{Error, Limits, Result, unlimited};
use sorrel_int::Integer;
use std::fmt::Debug;

/// A commutative ring with 1.
///
/// The functions for whole lists have a version here that is right for every ring. A ring replaces one
/// of them where a benchmark shows that this pays, and everything above gains from it.
pub trait Ring: Clone + PartialEq + Debug + Send + Sync + 'static {
    /// The elements. They don't know their ring.
    type Element: Clone + PartialEq + Debug + Send + Sync + 'static;

    /// The number 0.
    fn zero(&self) -> Self::Element;
    /// The number 1.
    fn one(&self) -> Self::Element;
    /// The element that an integer stands for.
    fn integer(&self, n: &Integer) -> Self::Element;
    /// Whether this is 0.
    fn is_zero(&self, a: &Self::Element) -> bool;
    /// `a + b`.
    fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element;
    /// `a - b`.
    fn sub(&self, a: &Self::Element, b: &Self::Element) -> Self::Element;
    /// `-a`.
    fn negate(&self, a: &Self::Element) -> Self::Element;
    /// `a * b`.
    fn mul(&self, a: &Self::Element, b: &Self::Element) -> Self::Element;
    /// The only element whose product with `b` is `a`, or an error if there is none or more than one.
    fn divide(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element>;
    /// The smallest number above zero that stands for 0, or 0 if there is none.
    fn characteristic(&self) -> Integer;
    /// How many elements there are, or 0 if they never end.
    fn size(&self) -> Integer;
    /// The element as text that Python can read.
    fn text(&self, a: &Self::Element) -> String;

    /// Whether this is 1.
    fn is_one(&self, a: &Self::Element) -> bool {
        *a == self.one()
    }

    /// `1 / a`, or an error if there is no such element.
    fn inverse(&self, a: &Self::Element) -> Result<Self::Element> {
        self.divide(&self.one(), a)
    }

    /// `sum += a`.
    fn add_to(&self, sum: &mut Self::Element, a: &Self::Element) {
        *sum = self.add(sum, a);
    }

    /// `sum += a * b`.
    fn add_product(&self, sum: &mut Self::Element, a: &Self::Element, b: &Self::Element) {
        self.add_to(sum, &self.mul(a, b));
    }

    /// `a` to a power. The power 0 is always 1.
    fn power(&self, a: &Self::Element, exponent: u64) -> Self::Element {
        unlimited(self.power_within(a, exponent, &Limits::none()))
    }

    /// `a * b`, or an error if a limit was reached. A ring with elements of any length replaces this.
    fn mul_within(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        limits: &Limits,
    ) -> Result<Self::Element> {
        limits.check()?;
        Ok(self.mul(a, b))
    }

    /// The same as [`Ring::divide`], or an error if a limit was reached. A ring with elements of any length
    /// replaces this.
    fn divide_within(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        limits: &Limits,
    ) -> Result<Self::Element> {
        limits.check()?;
        self.divide(a, b)
    }

    /// `a` to a power, or an error if a limit was reached.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_ring::{PrimeField, Ring};
    /// let field = PrimeField::new(7).unwrap();
    /// assert_eq!(field.power_within(&3, 6, &Limits::none()), Ok(1));
    /// let limits = Limits::none().with_seconds(0.0).unwrap();
    /// assert!(field.power_within(&3, 6, &limits).is_err());
    /// ```
    fn power_within(
        &self,
        a: &Self::Element,
        exponent: u64,
        limits: &Limits,
    ) -> Result<Self::Element> {
        let mut power = self.one();
        for place in (0..64 - exponent.leading_zeros()).rev() {
            power = self.mul_within(&power, &power, limits)?;
            if exponent >> place & 1 == 1 {
                power = self.mul_within(&power, a, limits)?;
            }
        }
        Ok(power)
    }

    /// `a` to a power of any size from 0 on.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// use sorrel_ring::{PrimeField, Ring};
    /// let field = PrimeField::new(7).unwrap();
    /// let exponent = Integer::from(6).power(100) + Integer::ONE;
    /// assert_eq!(field.power_long(&3, &exponent, &Limits::none()), Ok(3));
    /// ```
    fn power_long(
        &self,
        a: &Self::Element,
        exponent: &Integer,
        limits: &Limits,
    ) -> Result<Self::Element> {
        if exponent.is_negative() {
            return Err(Error::invalid("this power needs an exponent from 0 on"));
        }
        let digits = exponent.with_digits(|_, digits| digits.to_vec());
        let Some((&top, others)) = digits.split_last() else { return Ok(self.one()) };
        if !others.is_empty() && self.size().is_zero() {
            // Where elements get longer and longer, this refuses at once what no memory could hold at the
            // end. The power for the first digit alone could take minutes and all of the memory.
            self.power_within(a, u64::MAX, limits)?;
        }
        let mut power = self.power_within(a, top, limits)?;
        for &digit in others.iter().rev() {
            for _ in 0..2 {
                power = self.power_within(&power, 1 << 32, limits)?;
            }
            power = self.mul_within(&power, &self.power_within(a, digit, limits)?, limits)?;
        }
        Ok(power)
    }

    /// The sum of all `a[i] * b[i]`.
    fn dot(&self, a: &[Self::Element], b: &[Self::Element]) -> Self::Element {
        let mut sum = self.zero();
        a.iter().zip(b).for_each(|(a, b)| self.add_product(&mut sum, a, b));
        sum
    }

    /// `sum[i] += factor * row[i]` for all i.
    fn add_multiple(
        &self,
        sum: &mut [Self::Element],
        factor: &Self::Element,
        row: &[Self::Element],
    ) {
        sum.iter_mut().zip(row).for_each(|(sum, x)| self.add_product(sum, factor, x));
    }

    /// `row[i] *= factor` for all i.
    fn scale(&self, row: &mut [Self::Element], factor: &Self::Element) {
        row.iter_mut().for_each(|x| *x = self.mul(x, factor));
    }

    /// The product of two polynomials, given by their coefficients from the lowest one on. It has
    /// `a.len() + b.len() - 1` coefficients, of which the highest may be zero, or none.
    fn mul_polys(
        &self,
        a: &[Self::Element],
        b: &[Self::Element],
        limits: &Limits,
    ) -> Result<Vec<Self::Element>> {
        lists::mul_polys(self, a, b, limits)
    }

    /// `sum += a * b` for polynomials. The sum gets as many coefficients as it needs, and the highest ones
    /// may be zero.
    fn add_poly_product(
        &self,
        sum: &mut Vec<Self::Element>,
        a: &[Self::Element],
        b: &[Self::Element],
        limits: &Limits,
    ) -> Result<()> {
        let product = self.mul_polys(a, b, limits)?;
        sum.resize(sum.len().max(product.len()), self.zero());
        sum.iter_mut().zip(&product).for_each(|(sum, x)| self.add_to(sum, x));
        Ok(())
    }

    /// The quotient and the remainder of two polynomials, where `unit` is the inverse of the highest
    /// coefficient of `b`. The remainder has one coefficient less than `b`, or all of `a` if that is
    /// shorter, and the highest ones may be zero.
    fn div_polys(
        &self,
        a: &[Self::Element],
        b: &[Self::Element],
        unit: &Self::Element,
        limits: &Limits,
    ) -> Result<[Vec<Self::Element>; 2]> {
        lists::div_polys(self, a, b, unit, limits)
    }

    /// Below which lengths Euclid's algorithm for polynomials goes step by step: inside the half-gcd method,
    /// and before that method is used at all. A ring whose own `div_polys` is fast has larger ones.
    fn euclid_by_steps(&self) -> [usize; 2] {
        [60, 180]
    }

    /// The values of a polynomial at some points. This one is best for a few points, or when numbers don't
    /// get longer.
    fn values(
        &self,
        f: &[Self::Element],
        points: &[Self::Element],
        limits: &Limits,
    ) -> Result<Vec<Self::Element>> {
        points.iter().map(|x| lists::value(self, f, x, limits)).collect()
    }

    /// The product of a matrix with `shape[0]` rows and `shape[1]` columns, and one with `shape[1]` rows
    /// and `shape[2]` columns. Both are given row by row.
    fn mul_matrices(
        &self,
        shape: [usize; 3],
        a: &[Self::Element],
        b: &[Self::Element],
        limits: &Limits,
    ) -> Result<Vec<Self::Element>> {
        lists::mul_matrices(self, shape, a, b, limits)
    }
}

/// A ring in which a product is only zero when one of its factors is.
pub trait Domain: Ring {}

/// A ring in which everything but zero has an inverse.
pub trait Field: Domain {}

/// A ring with division with remainder, so that Euclid's algorithm works.
pub trait EuclideanDomain: Domain {
    /// The quotient and a remainder that is smaller than `b`, in the sense of this ring.
    fn div_rem(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        limits: &Limits,
    ) -> Result<(Self::Element, Self::Element)>;

    /// The greatest common divisor g, and an s and a t with `g = s * a + t * b`.
    fn extended_gcd(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        limits: &Limits,
    ) -> Result<[Self::Element; 3]>;

    /// The element that leaves the remainder `a` modulo `m` and `b` modulo `n`, as small as this ring's
    /// division makes it, or an error if there is none.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// use sorrel_ring::{EuclideanDomain, ZZ};
    /// let [a, m, b, n] = [2, 3, 3, 5].map(Integer::from);
    /// assert_eq!(ZZ.combine([&a, &m], [&b, &n], &Limits::none()), Ok(Integer::from(8)));
    /// ```
    fn combine(
        &self,
        [a, m]: [&Self::Element; 2],
        [b, n]: [&Self::Element; 2],
        limits: &Limits,
    ) -> Result<Self::Element> {
        let [common, s, _] = self.extended_gcd(m, n, limits)?;
        let (steps, rest) = self.div_rem(&self.sub(b, a), &common, limits)?;
        if !self.is_zero(&rest) {
            return Err(Error::invalid("no number has both of these remainders"));
        }
        let other = self.div_rem(n, &common, limits)?.0;
        let steps = self.div_rem(&self.mul(&steps, &s), &other, limits)?.1;
        Ok(self.add(a, &self.mul(&steps, m)))
    }
}
