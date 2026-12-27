//! Residues as whole numbers, for processors without a fused multiply-add. There, one of those would
//! become a slow call to a function.
//!
//! The products are Shoup's, and most sums are not reduced at once. (Harvey, "Faster arithmetic for
//! number-theoretic transforms", Journal of Symbolic Computation 60, 2014.)
//!
//! **Why nothing overflows.** All primes p are below 2^60, so 16 * p fits into a word.
//!
//! - A product is below 2 * p, whatever the first factor is.
//! - A loose value is below 6 * p in a forward transform. In each step the largest sum is a loose value
//!   and a product, below 8 * p, and an output is a sum of two products and a value below 2 * p.
//! - In a backward transform every value between two steps is below 2 * p, and a sum of four below 8 * p.

use super::Arithmetic;
use crate::{Fixed, Modulus};

#[derive(Clone, Copy)]
pub(crate) struct Whole {
    p: Modulus,
    twice: u64,
    /// 1, prepared as a factor. Multiplying with it reduces any word.
    one: Fixed,
}

impl Arithmetic for Whole {
    type Value = u64;
    type Root = Fixed;
    const BITS: f64 = 59.99;
    const PRIMES: [u64; 8] = [
        1_152_921_092_289_986_561,
        1_152_920_989_210_771_457,
        1_152_920_933_376_196_609,
        1_152_920_821_707_046_913,
        1_152_920_783_052_341_249,
        1_152_920_731_512_733_697,
        1_152_920_692_858_028_033,
        1_152_920_512_469_401_601,
    ];

    fn new(p: Modulus) -> Whole {
        Whole { p, twice: 2 * p.value(), one: p.fixed(1) }
    }

    #[inline(always)]
    fn root(&self, value: u64) -> Fixed {
        self.p.fixed(value)
    }

    #[inline(always)]
    fn negate_root(&self, root: Fixed) -> Fixed {
        // w * 2^64 / p is no whole number, so the two quotients add up to 2^64 - 1.
        Fixed { value: self.p.value() - root.value, quotient: !root.quotient }
    }

    #[inline(always)]
    fn load(&self, word: u64) -> u64 {
        self.p.mul_lazy(word, self.one)
    }

    #[inline(always)]
    fn store(&self, value: u64) -> u64 {
        self.p.mul_fixed(value, self.one)
    }

    #[inline(always)]
    fn add(&self, a: u64, b: u64) -> u64 {
        a + b
    }

    /// For a `b` below 2 * p.
    #[inline(always)]
    fn sub(&self, a: u64, b: u64) -> u64 {
        a + self.twice - b
    }

    /// For a `b` below 4 * p.
    #[inline(always)]
    fn sub_sum(&self, a: u64, b: u64) -> u64 {
        a + 2 * self.twice - b
    }

    #[inline(always)]
    fn mul(&self, a: u64, b: Fixed) -> u64 {
        self.p.mul_lazy(a, b)
    }

    #[inline(always)]
    fn product(&self, a: u64, b: u64) -> u64 {
        // Below (2 * p)^2, which is below p * 2^64.
        self.p.reduce_below(u128::from(self.reduce(a)) * u128::from(self.reduce(b)))
    }

    /// From below 8 * p to below 2 * p.
    #[inline(always)]
    fn reduce(&self, a: u64) -> u64 {
        let a = if a >= 2 * self.twice { a - 2 * self.twice } else { a };
        if a >= self.twice { a - self.twice } else { a }
    }

    #[inline(always)]
    fn settle(&self, a: u64) -> u64 {
        self.reduce(a)
    }
}
