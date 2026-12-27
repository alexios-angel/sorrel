//! Residues as floating-point numbers, for processors that multiply and add in one step.
//!
//! The method is van der Hoeven, Lecerf and Quintin, "Modular SIMD arithmetic in Mathemagix", ACM
//! Transactions on Mathematical Software 43 (2016). No loop here names a vector instruction: the
//! compiler finds them.
//!
//! **Why nothing is ever rounded.** All primes p are below 2^49.5. Let x be up to X * p in size, and w at
//! most p / 2. In `mul`, the quotient x * w / p is found with a relative error below 3 * 2^-53, so it is
//! wrong by less than 0.133 * X, and rounding it to a whole number adds 0.5. The result is therefore
//! below (0.5 + 0.133 * X) * p, and it is exact, because it is a whole number below 2^53.
//!
//! - A loose value is below 2.2 * p. The four outputs of a forward step stay below
//!   (1.566 + 0.283 * 2.2) * p, which is 2.19 * p.
//! - In a backward step the largest sum has four loose values, 8.8 * p, which is below 2^53. The second
//!   output is the largest one, with (1 + 0.531 * 2.2) * p, which is 2.17 * p.

use super::Arithmetic;
use crate::Modulus;

#[derive(Clone, Copy)]
pub(crate) struct Float {
    p: f64,
    inverse: f64,
}

const TWO_32: f64 = 4_294_967_296.0;
const TWO_52: f64 = 4_503_599_627_370_496.0;

impl Float {
    #[inline(always)]
    fn nearest(self, x: f64) -> f64 {
        (x * self.inverse).round_ties_even()
    }

    /// A whole number from 0 to 2^52 as a word. The compiler can do this to four numbers at once.
    #[inline(always)]
    fn to_word(x: f64) -> u64 {
        (x + TWO_52).to_bits() & ((1 << 52) - 1)
    }
}

impl Arithmetic for Float {
    type Value = f64;
    /// Between -p / 2 and p / 2.
    type Root = f64;
    const BITS: f64 = 49.49;
    const PRIMES: [u64; 8] = [
        796_119_432_953_857,
        796_007_763_804_161,
        795_943_339_294_721,
        795_750_065_766_401,
        795_604_036_878_337,
        795_526_727_467_009,
        795_436_533_153_793,
        795_299_094_200_321,
    ];

    fn new(p: Modulus) -> Float {
        let p = p.value() as f64;
        Float { p, inverse: 1.0 / p }
    }

    #[inline(always)]
    fn root(&self, value: u64) -> f64 {
        let x = value as f64;
        if x > self.p / 2.0 { x - self.p } else { x }
    }

    #[inline(always)]
    fn negate_root(&self, root: f64) -> f64 {
        -root
    }

    #[inline(always)]
    fn load(&self, word: u64) -> f64 {
        // Each half is exact. The product is below 2^64, and its quotient by p below 2^15.
        let (high, low) = (f64::from((word >> 32) as u32), f64::from(word as u32));
        let top = self.reduce(high);
        self.reduce(self.product(top, TWO_32) + low)
    }

    #[inline(always)]
    fn store(&self, value: f64) -> u64 {
        let x = self.reduce(value);
        Float::to_word(if x < 0.0 { x + self.p } else { x })
    }

    #[inline(always)]
    fn add(&self, a: f64, b: f64) -> f64 {
        a + b
    }

    #[inline(always)]
    fn sub(&self, a: f64, b: f64) -> f64 {
        a - b
    }

    #[inline(always)]
    fn sub_sum(&self, a: f64, b: f64) -> f64 {
        a - b
    }

    #[inline(always)]
    fn mul(&self, a: f64, b: f64) -> f64 {
        let high = a * b;
        let low = a.mul_add(b, -high);
        (-self.nearest(high)).mul_add(self.p, high) + low
    }

    #[inline(always)]
    fn product(&self, a: f64, b: f64) -> f64 {
        self.mul(a, self.reduce(b))
    }

    #[inline(always)]
    fn reduce(&self, a: f64) -> f64 {
        (-self.nearest(a)).mul_add(self.p, a)
    }

    #[inline(always)]
    fn settle(&self, a: f64) -> f64 {
        a
    }
}
