//! The ring of the integers and the field of the fractions.

use crate::ring::{Domain, EuclideanDomain, Field, Ring};
use crate::{fraction_lists, integer_lists};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};

/// The ring of all integers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Integers;

/// The integers. The name is the one that mathematicians use.
pub const ZZ: Integers = Integers;

/// The field of all fractions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Rationals;

/// The fractions, which mathematicians call the rational numbers.
pub const QQ: Rationals = Rationals;

impl Ring for Integers {
    type Element = Integer;

    #[inline]
    fn zero(&self) -> Integer {
        Integer::ZERO
    }
    #[inline]
    fn one(&self) -> Integer {
        Integer::ONE
    }
    fn integer(&self, n: &Integer) -> Integer {
        n.clone()
    }
    #[inline]
    fn is_zero(&self, a: &Integer) -> bool {
        a.is_zero()
    }
    #[inline]
    fn add(&self, a: &Integer, b: &Integer) -> Integer {
        a + b
    }
    #[inline]
    fn sub(&self, a: &Integer, b: &Integer) -> Integer {
        a - b
    }
    fn negate(&self, a: &Integer) -> Integer {
        -a
    }
    #[inline]
    fn mul(&self, a: &Integer, b: &Integer) -> Integer {
        a * b
    }
    fn divide(&self, a: &Integer, b: &Integer) -> Result<Integer> {
        match a.checked_quotient(b) {
            Some(quotient) => Ok(quotient),
            None if b.is_zero() => Err(Error::DivisionByZero),
            None => Err(Error::NotInvertible(format!("{a} is not a multiple of {b}"))),
        }
    }
    fn characteristic(&self) -> Integer {
        Integer::ZERO
    }
    fn size(&self) -> Integer {
        Integer::ZERO
    }
    fn text(&self, a: &Integer) -> String {
        a.to_string()
    }
    fn add_to(&self, sum: &mut Integer, a: &Integer) {
        *sum += a;
    }
    fn add_product(&self, sum: &mut Integer, a: &Integer, b: &Integer) {
        sum.add_product(a, b);
    }
    fn mul_within(&self, a: &Integer, b: &Integer, limits: &Limits) -> Result<Integer> {
        a.multiply(b, limits)
    }
    fn power_within(&self, a: &Integer, exponent: u64, limits: &Limits) -> Result<Integer> {
        a.power_within(exponent, limits)
    }
    fn dot(&self, a: &[Integer], b: &[Integer]) -> Integer {
        Integer::dot(a, b)
    }
    fn mul_polys(&self, a: &[Integer], b: &[Integer], limits: &Limits) -> Result<Vec<Integer>> {
        integer_lists::mul_polys(a, b, limits)
    }
    fn values(&self, f: &[Integer], points: &[Integer], limits: &Limits) -> Result<Vec<Integer>> {
        points.iter().map(|x| Ok(integer_lists::value(f, [x, &Integer::ONE], limits)?.0)).collect()
    }
    fn mul_matrices(
        &self,
        shape: [usize; 3],
        a: &[Integer],
        b: &[Integer],
        limits: &Limits,
    ) -> Result<Vec<Integer>> {
        integer_lists::mul_matrices(shape, a, b, limits)
    }
}

impl Domain for Integers {}

impl EuclideanDomain for Integers {
    /// The quotient is rounded down, and the remainder has the sign of `b`.
    fn div_rem(&self, a: &Integer, b: &Integer, limits: &Limits) -> Result<(Integer, Integer)> {
        a.div_rem_within(b, limits)
    }

    fn extended_gcd(&self, a: &Integer, b: &Integer, limits: &Limits) -> Result<[Integer; 3]> {
        a.extended_gcd(b, limits).map(|(g, s, t)| [g, s, t])
    }
}

impl Ring for Rationals {
    type Element = Fraction;

    fn zero(&self) -> Fraction {
        Fraction::ZERO
    }
    fn one(&self) -> Fraction {
        Fraction::ONE
    }
    fn integer(&self, n: &Integer) -> Fraction {
        Fraction::from(n.clone())
    }
    #[inline]
    fn is_zero(&self, a: &Fraction) -> bool {
        a.is_zero()
    }
    fn add(&self, a: &Fraction, b: &Fraction) -> Fraction {
        a + b
    }
    fn sub(&self, a: &Fraction, b: &Fraction) -> Fraction {
        a - b
    }
    fn negate(&self, a: &Fraction) -> Fraction {
        -a.clone()
    }
    fn mul(&self, a: &Fraction, b: &Fraction) -> Fraction {
        a * b
    }
    fn divide(&self, a: &Fraction, b: &Fraction) -> Result<Fraction> {
        a.divide(b)
    }
    fn characteristic(&self) -> Integer {
        Integer::ZERO
    }
    fn size(&self) -> Integer {
        Integer::ZERO
    }
    fn text(&self, a: &Fraction) -> String {
        a.to_string()
    }
    fn mul_within(&self, a: &Fraction, b: &Fraction, limits: &Limits) -> Result<Fraction> {
        a.multiply(b, limits)
    }
    fn divide_within(&self, a: &Fraction, b: &Fraction, limits: &Limits) -> Result<Fraction> {
        a.multiply(&b.inverse()?, limits)
    }
    fn power_within(&self, a: &Fraction, exponent: u64, limits: &Limits) -> Result<Fraction> {
        a.power_within(exponent, limits)
    }
    fn dot(&self, a: &[Fraction], b: &[Fraction]) -> Fraction {
        Fraction::dot(a, b)
    }
    fn mul_polys(&self, a: &[Fraction], b: &[Fraction], limits: &Limits) -> Result<Vec<Fraction>> {
        fraction_lists::mul_polys(a, b, limits)
    }
    fn values(
        &self,
        f: &[Fraction],
        points: &[Fraction],
        limits: &Limits,
    ) -> Result<Vec<Fraction>> {
        fraction_lists::values(f, points, limits)
    }
    fn mul_matrices(
        &self,
        shape: [usize; 3],
        a: &[Fraction],
        b: &[Fraction],
        limits: &Limits,
    ) -> Result<Vec<Fraction>> {
        fraction_lists::mul_matrices(shape, a, b, limits)
    }
}

impl Domain for Rationals {}
impl Field for Rationals {}
