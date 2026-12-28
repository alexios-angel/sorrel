//! Sums of products of coefficients. They are only brought into their final form when they are complete.

use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_ring::Ring;
use sorrel_word::Modulus;

/// How a sum of products is kept until it is complete.
pub(crate) trait Sums {
    /// A coefficient of a factor.
    type Number: Copy;
    /// A sum that may grow.
    type Sum: Clone;
    /// A coefficient of the product.
    type Element;

    /// The sum of nothing.
    fn zero(&self) -> Self::Sum;
    /// `sum += a * b`.
    fn add(&self, sum: &mut Self::Sum, a: Self::Number, b: Self::Number) -> Result<()>;
    /// The coefficient, unless it is 0.
    fn finish(&self, sum: Self::Sum) -> Option<Self::Element>;
}

/// Sums of products of words that together stay below 2^127.
pub(crate) struct WordSums;

impl Sums for WordSums {
    type Number = i64;
    type Sum = i128;
    type Element = Integer;

    #[inline]
    fn zero(&self) -> i128 {
        0
    }
    #[inline]
    fn add(&self, sum: &mut i128, a: i64, b: i64) -> Result<()> {
        *sum += i128::from(a) * i128::from(b);
        Ok(())
    }
    #[inline]
    fn finish(&self, sum: i128) -> Option<Integer> {
        (sum != 0).then(|| Integer::from(sum))
    }
}

/// Sums of any products of words, in 192 bits. The last number counts multiples of 2^128.
pub(crate) struct LongSums;

impl Sums for LongSums {
    type Number = i64;
    type Sum = (u128, i64);
    type Element = Integer;

    #[inline]
    fn zero(&self) -> (u128, i64) {
        (0, 0)
    }
    #[inline]
    fn add(&self, sum: &mut (u128, i64), a: i64, b: i64) -> Result<()> {
        let product = i128::from(a) * i128::from(b);
        let (low, carry) = sum.0.overflowing_add(product as u128);
        // A negative product is 2^128 less than what was added.
        *sum = (low, sum.1 + i64::from(carry) - i64::from(product < 0));
        Ok(())
    }
    fn finish(&self, (low, high): (u128, i64)) -> Option<Integer> {
        let is_negative = high < 0;
        let (low, high) = match is_negative {
            true => (low.wrapping_neg(), high.unsigned_abs() - u64::from(low != 0)),
            false => (low, high.unsigned_abs()),
        };
        let digits = [low as u64, (low >> 64) as u64, high];
        (digits != [0; 3]).then(|| Integer::from_digits(is_negative, &digits))
    }
}

/// Sums of products of residues. What goes beyond 2^128 comes back as its residue.
pub(crate) struct ResidueSums<'a> {
    modulus: &'a Modulus,
    /// 2^128 modulo the modulus.
    beyond: u128,
}

impl<'a> ResidueSums<'a> {
    pub fn new(modulus: &'a Modulus) -> ResidueSums<'a> {
        let word = modulus.reduce_wide(1 << 64);
        ResidueSums { modulus, beyond: modulus.mul(word, word).into() }
    }
}

impl Sums for ResidueSums<'_> {
    type Number = u64;
    type Sum = u128;
    type Element = u64;

    #[inline]
    fn zero(&self) -> u128 {
        0
    }
    #[inline]
    fn add(&self, sum: &mut u128, a: u64, b: u64) -> Result<()> {
        let (low, carry) = sum.overflowing_add(u128::from(a) * u128::from(b));
        // A product is at most (2^64 - 1)^2, so there is room for one more word after a carry.
        *sum = low + if carry { self.beyond } else { 0 };
        Ok(())
    }
    #[inline]
    fn finish(&self, sum: u128) -> Option<u64> {
        Some(self.modulus.reduce_wide(sum)).filter(|&residue| residue != 0)
    }
}

/// Sums in the ring itself. The limits are there when the elements may be so long that a single product
/// takes a while.
pub(crate) struct RingSums<'a, R> {
    pub ring: &'a R,
    pub limits: Option<&'a Limits>,
}

impl<'a, R: Ring> Sums for RingSums<'a, R> {
    type Number = &'a R::Element;
    type Sum = R::Element;
    type Element = R::Element;

    fn zero(&self) -> R::Element {
        self.ring.zero()
    }
    #[inline]
    fn add(&self, sum: &mut R::Element, a: &R::Element, b: &R::Element) -> Result<()> {
        match self.limits {
            None => self.ring.add_product(sum, a, b),
            Some(limits) => self.ring.add_to(sum, &self.ring.mul_within(a, b, limits)?),
        }
        Ok(())
    }
    fn finish(&self, sum: R::Element) -> Option<R::Element> {
        Some(sum).filter(|sum| !self.ring.is_zero(sum))
    }
}
