//! Products modulo an odd number of one word without any division.

use sorrel_base::{Error, Result};

/// Arithmetic modulo an odd number n in Montgomery's form, where each residue x stands for x / 2^64
/// modulo n. A product then needs three products of words and no division (Montgomery, "Modular
/// multiplication without trial division", 1985).
///
/// All values are residues from 0 to n - 1 in this form. [`Montgomery::enter`] brings a number in, and
/// [`Montgomery::leave`] takes it out again.
///
/// ```
/// use sorrel_word::Montgomery;
/// let m = Montgomery::new(1_000_000_007).unwrap();
/// let [a, b] = [123_456_789, 987_654_321].map(|x| m.enter(x));
/// assert_eq!(m.leave(m.mul(a, b)), 259_106_859);
/// assert_eq!(m.leave(m.power(a, 1_000_000_006)), 1);
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Montgomery {
    n: u64,
    /// The inverse of n modulo 2^64.
    inverse: u64,
    /// What stands for 1, which is 2^64 modulo n.
    one: u64,
}

impl Montgomery {
    /// Prepares an odd modulus. An even one has no inverse modulo 2^64, and is refused.
    pub fn new(n: u64) -> Result<Montgomery> {
        if n.is_multiple_of(2) {
            return Err(Error::invalid(format!("{n} is no odd modulus")));
        }
        // 3n xor 2 is right in its lowest five bits, and each step of Newton's method doubles that
        // (Montgomery, "Modular multiplication without trial division", 1985).
        let mut inverse = 3u64.wrapping_mul(n) ^ 2;
        for _ in 0..4 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(n.wrapping_mul(inverse)));
        }
        // 2^64 - n is 2^64 modulo n already when n has 64 bits, and that saves a division.
        let one = if n >> 63 == 1 { n.wrapping_neg() } else { n.wrapping_neg() % n };
        Ok(Montgomery { n, inverse, one })
    }

    /// The modulus.
    #[must_use]
    #[inline(always)]
    pub fn modulus(&self) -> u64 {
        self.n
    }

    /// What stands for 1.
    #[must_use]
    #[inline(always)]
    pub fn one(&self) -> u64 {
        self.one
    }

    /// What stands for any word.
    #[must_use]
    #[inline]
    pub fn enter(&self, x: u64) -> u64 {
        ((u128::from(x) << 64) % u128::from(self.n)) as u64
    }

    /// The residue that `x` stands for.
    #[must_use]
    #[inline]
    pub fn leave(&self, x: u64) -> u64 {
        self.reduce(u128::from(x))
    }

    /// `x / 2^64` modulo n, for an `x` below n * 2^64.
    #[inline(always)]
    fn reduce(&self, x: u128) -> u64 {
        // A multiple of n with the same lowest word as x leaves x / 2^64 when it is taken away.
        let times = (x as u64).wrapping_mul(self.inverse);
        let cancel = ((u128::from(times) * u128::from(self.n)) >> 64) as u64;
        let (difference, is_below) = ((x >> 64) as u64).overflowing_sub(cancel);
        if is_below { difference.wrapping_add(self.n) } else { difference }
    }

    /// `a * b`.
    #[must_use]
    #[inline(always)]
    pub fn mul(&self, a: u64, b: u64) -> u64 {
        self.reduce(u128::from(a) * u128::from(b))
    }

    /// `a + b`.
    #[must_use]
    #[inline(always)]
    pub fn add(&self, a: u64, b: u64) -> u64 {
        let (sum, is_over) = a.overflowing_add(b);
        if is_over || sum >= self.n { sum.wrapping_sub(self.n) } else { sum }
    }

    /// `a - b`.
    #[must_use]
    #[inline(always)]
    pub fn sub(&self, a: u64, b: u64) -> u64 {
        let (difference, is_below) = a.overflowing_sub(b);
        if is_below { difference.wrapping_add(self.n) } else { difference }
    }

    /// `a / 2`.
    #[must_use]
    #[inline(always)]
    pub fn half(&self, a: u64) -> u64 {
        // For an odd a, a + n is even, and (a + n) / 2 is below n.
        (a >> 1) + if a & 1 == 1 { (self.n >> 1) + 1 } else { 0 }
    }

    /// `a` to a power. Zero to the power of zero is one.
    #[must_use]
    pub fn power(&self, a: u64, exponent: u64) -> u64 {
        let mut power = self.one;
        for place in (0..64 - exponent.leading_zeros()).rev() {
            power = self.mul(power, power);
            if exponent >> place & 1 == 1 {
                power = self.mul(power, a);
            }
        }
        power
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::MODULI;
    use sorrel_base::Random;

    fn slow(a: u64, b: u64, n: u64) -> u64 {
        (u128::from(a) * u128::from(b) % u128::from(n)) as u64
    }

    fn check(m: &Montgomery, x: u64, y: u64) {
        let n = m.modulus();
        let [a, b] = [x, y].map(|x| m.enter(x));
        assert_eq!(m.leave(a), x % n);
        assert_eq!(m.leave(m.mul(a, b)), slow(x, y, n), "{x} * {y} mod {n}");
        assert_eq!(
            m.leave(m.add(a, b)),
            ((u128::from(x % n) + u128::from(y % n)) % u128::from(n)) as u64
        );
        assert_eq!(m.add(m.sub(a, b), b), a);
        assert_eq!(m.add(m.half(a), m.half(a)), a);
        let exponent = y % 100;
        assert_eq!(m.power(a, exponent), (0..exponent).fold(m.one(), |p, _| m.mul(p, a)));
    }

    #[test]
    fn agrees_with_division() {
        let mut random = Random::new(1);
        let odd = MODULI.into_iter().filter(|n| n % 2 == 1);
        for n in odd.chain([3, 5, (1 << 63) + 1, u64::MAX - 2]) {
            let m = Montgomery::new(n).unwrap();
            // The largest residues are where carries get lost.
            check(&m, n - 1, n - 1);
            check(&m, u64::MAX, u64::MAX);
            for _ in 0..300 {
                check(&m, random.word(), random.word());
            }
        }
    }

    #[test]
    fn even_moduli_are_refused() {
        assert!(Montgomery::new(0).is_err() && Montgomery::new(1 << 40).is_err());
        assert_eq!(Montgomery::new(1).unwrap().one(), 0);
    }
}
