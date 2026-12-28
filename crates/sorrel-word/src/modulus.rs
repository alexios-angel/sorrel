//! Arithmetic modulo a number that fits into one word.

use sorrel_base::{Error, Result};

/// A modulus from 1 to 2^64 - 1, together with a reciprocal that turns divisions into products.
///
/// The method is Möller and Granlund, "Improved division by invariant integers", IEEE Transactions on
/// Computers 60 (2011).
///
/// ```
/// use sorrel_word::Modulus;
/// let m = Modulus::new(1_000_000_007).unwrap();
/// assert_eq!(m.mul(123_456_789, 987_654_321), 259_106_859);
/// assert_eq!(m.mul(3, m.inverse(3).unwrap()), 1);
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Modulus {
    value: u64,
    /// The value, moved up until its highest bit is set.
    normalized: u64,
    shift: u32,
    /// floor((2^128 - 1) / normalized) - 2^64
    reciprocal: u64,
}

/// A number that many others will be multiplied with, together with its quotient by the modulus.
/// This is Shoup's trick. It works for moduli below 2^63.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Fixed {
    pub(crate) value: u64,
    pub(crate) quotient: u64,
}

impl Modulus {
    /// Prepares a modulus. Zero is none.
    pub fn new(value: u64) -> Result<Modulus> {
        if value == 0 {
            return Err(Error::DivisionByZero);
        }
        let shift = value.leading_zeros();
        let normalized = value << shift;
        let reciprocal = (u128::MAX / u128::from(normalized)) as u64;
        Ok(Modulus { value, normalized, shift, reciprocal })
    }

    /// The modulus itself.
    #[must_use]
    #[inline(always)]
    pub fn value(&self) -> u64 {
        self.value
    }

    /// How many bits the modulus has.
    #[must_use]
    #[inline(always)]
    pub fn bits(&self) -> u32 {
        64 - self.shift
    }

    /// The remainder of `high * 2^64 + low`, where `high` is below the normalized modulus and the
    /// whole number has been moved up as far as the modulus. The remainder is moved up, too.
    #[inline(always)]
    fn divide(&self, high: u64, low: u64) -> (u64, u64) {
        let guess = u128::from(self.reciprocal) * u128::from(high)
            + (u128::from(high) << 64 | u128::from(low));
        let mut quotient = ((guess >> 64) as u64).wrapping_add(1);
        let mut rest = low.wrapping_sub(quotient.wrapping_mul(self.normalized));
        if rest > guess as u64 {
            quotient = quotient.wrapping_sub(1);
            rest = rest.wrapping_add(self.normalized);
        }
        if rest >= self.normalized {
            quotient = quotient.wrapping_add(1);
            rest -= self.normalized;
        }
        (quotient, rest)
    }

    /// `x` modulo the modulus.
    #[must_use]
    #[inline(always)]
    pub fn reduce(&self, x: u64) -> u64 {
        if x < self.value { x } else { self.reduce_below(u128::from(x)) }
    }

    /// `x` modulo the modulus, for an `x` below the modulus times 2^64. All products are.
    #[inline(always)]
    pub(crate) fn reduce_below(&self, x: u128) -> u64 {
        // The shift is always below 64, and knowing that saves the compiler half of the work for it.
        let shift = self.shift & 63;
        let x = x << shift;
        self.divide((x >> 64) as u64, x as u64).1 >> shift
    }

    /// `x` modulo the modulus.
    #[must_use]
    #[inline]
    pub fn reduce_wide(&self, x: u128) -> u64 {
        let high = self.reduce((x >> 64) as u64);
        self.reduce_below(u128::from(high) << 64 | u128::from(x as u64))
    }

    /// The residue of a negative or positive number.
    #[must_use]
    #[inline]
    pub fn reduce_signed(&self, x: i64) -> u64 {
        let size = self.reduce(x.unsigned_abs());
        if x < 0 { self.negate(size) } else { size }
    }

    /// The quotient and the remainder of `high * 2^64 + low` for `high` below the modulus.
    #[must_use]
    #[inline(always)]
    pub fn div_rem_wide(&self, high: u64, low: u64) -> (u64, u64) {
        debug_assert!(high < self.value);
        let x = (u128::from(high) << 64 | u128::from(low)) << self.shift;
        let (quotient, rest) = self.divide((x >> 64) as u64, x as u64);
        (quotient, rest >> self.shift)
    }

    /// `a + b`. Like all operations below, it wants residues, and it gives one.
    #[must_use]
    #[inline(always)]
    pub fn add(&self, a: u64, b: u64) -> u64 {
        let room = self.value - b;
        if a >= room { a - room } else { a + b }
    }

    /// `a - b`.
    #[must_use]
    #[inline(always)]
    pub fn sub(&self, a: u64, b: u64) -> u64 {
        if a >= b { a - b } else { a + (self.value - b) }
    }

    /// `-a`.
    #[must_use]
    #[inline(always)]
    pub fn negate(&self, a: u64) -> u64 {
        if a == 0 { 0 } else { self.value - a }
    }

    /// `a * b`.
    #[must_use]
    #[inline(always)]
    pub fn mul(&self, a: u64, b: u64) -> u64 {
        self.reduce_below(u128::from(a) * u128::from(b))
    }

    /// `a * b + c`.
    #[must_use]
    #[inline(always)]
    pub fn mul_add(&self, a: u64, b: u64, c: u64) -> u64 {
        // (n - 1)^2 + n - 1 is still below n * 2^64.
        self.reduce_below(u128::from(a) * u128::from(b) + u128::from(c))
    }

    /// `a` to a power. Zero to the power of zero is one.
    #[must_use]
    pub fn power(&self, a: u64, mut exponent: u64) -> u64 {
        let (mut square, mut result) = (a, self.reduce(1));
        while exponent > 0 {
            if exponent & 1 == 1 {
                result = self.mul(result, square);
            }
            exponent >>= 1;
            if exponent > 0 {
                square = self.mul(square, square);
            }
        }
        result
    }

    /// The inverse of `a`, or why there is none.
    pub fn inverse(&self, a: u64) -> Result<u64> {
        // Euclid's algorithm. Each `x` is what `a` has to be multiplied with to give the number next
        // to it, and the signs of the `x` take turns.
        let (mut r, mut s) = (self.value, a);
        let (mut x, mut y) = (0u64, 1u64);
        let mut is_negative = false;
        while s != 0 {
            let quotient = r / s;
            (r, s) = (s, r - quotient * s);
            (x, y) = (y, x.wrapping_add(quotient.wrapping_mul(y)));
            is_negative = !is_negative;
        }
        match r {
            1 if self.value == 1 => Ok(0),
            1 if is_negative => Ok(x),
            1 => Ok(self.value - x),
            _ if a == 0 => Err(Error::DivisionByZero),
            _ => Err(Error::NotInvertible(format!("{a} has no inverse modulo {}", self.value))),
        }
    }

    /// Prepares a residue for many products. The modulus has to be below 2^63.
    #[must_use]
    #[inline]
    pub fn fixed(&self, value: u64) -> Fixed {
        debug_assert!(self.shift > 0 && value < self.value);
        let x = u128::from(value) << (64 + self.shift);
        Fixed { value, quotient: self.divide((x >> 64) as u64, 0).0 }
    }

    /// `a * b` for a prepared `b`. Here `a` may be any word.
    #[must_use]
    #[inline(always)]
    pub fn mul_fixed(&self, a: u64, b: Fixed) -> u64 {
        let rest = self.mul_lazy(a, b);
        if rest >= self.value { rest - self.value } else { rest }
    }

    /// `a * b` for a prepared `b`, up to one modulus too large.
    #[inline(always)]
    pub(crate) fn mul_lazy(&self, a: u64, b: Fixed) -> u64 {
        let quotient = (u128::from(a) * u128::from(b.quotient)) >> 64;
        a.wrapping_mul(b.value).wrapping_sub((quotient as u64).wrapping_mul(self.value))
    }

    /// The sum of all `a[i] * b[i]`, for residues.
    ///
    /// ```
    /// use sorrel_word::Modulus;
    /// let m = Modulus::new(7).unwrap();
    /// assert_eq!(m.dot(&[1, 2, 3], &[4, 5, 6]), 32 % 7);
    /// ```
    #[must_use]
    pub fn dot(&self, a: &[u64], b: &[u64]) -> u64 {
        if self.bits() <= 32 { self.dot_short(a, b) } else { self.dot_long(a, b) }
    }

    /// Products fit into a word. The compiler does four at a time where the processor can.
    fn dot_short(&self, a: &[u64], b: &[u64]) -> u64 {
        // So many products can be added before a word is full.
        let together = 1usize << (64 - 2 * self.bits()).min(6);
        let (mut low, mut high) = (0u64, 0u64);
        for (a, b) in a.chunks(together).zip(b.chunks(together)) {
            let sum = a.iter().zip(b).fold(0u64, |sum, (&a, &b)| {
                sum.wrapping_add(u64::from(a as u32) * u64::from(b as u32))
            });
            low += sum & 0xffff_ffff;
            high += sum >> 32;
        }
        self.reduce_wide((u128::from(high) << 32) + u128::from(low))
    }

    fn dot_long(&self, a: &[u64], b: &[u64]) -> u64 {
        let product = |(&a, &b): (&u64, &u64)| u128::from(a) * u128::from(b);
        // The sum of this many products fits into two words.
        let together = 1usize << (128 - 2 * self.bits()).min(6);
        let (mut low, mut high) = (0u128, 0u128);
        for (a, b) in a.chunks(together).zip(b.chunks(together)) {
            let sum: u128 = a.iter().zip(b).map(product).sum();
            low += sum & u128::from(u64::MAX);
            high += sum >> 64;
        }
        let high = self.reduce_wide(high + (low >> 64));
        self.reduce_wide(u128::from(high) << 64 | u128::from(low as u64))
    }

    /// Adds `factor * row[i]` to each `sum[i]`.
    ///
    /// ```
    /// use sorrel_word::Modulus;
    /// let m = Modulus::new(7).unwrap();
    /// let mut sum = [1, 2, 3];
    /// m.add_multiple(&mut sum, 2, &[4, 5, 6]);
    /// assert_eq!(sum, [2, 5, 1]);
    /// ```
    pub fn add_multiple(&self, sum: &mut [u64], factor: u64, row: &[u64]) {
        if self.shift == 0 {
            for (sum, &x) in sum.iter_mut().zip(row) {
                *sum = self.mul_add(x, factor, *sum);
            }
            return;
        }
        let factor = self.fixed(factor);
        for (sum, &x) in sum.iter_mut().zip(row) {
            *sum = self.add(*sum, self.mul_fixed(x, factor));
        }
    }

    /// Adds `f * a[i] + g * b[i]` to each `sum[i]`, with one reduction for both products.
    ///
    /// ```
    /// use sorrel_word::Modulus;
    /// let m = Modulus::new(7).unwrap();
    /// let mut sum = [1, 2];
    /// m.add_two_multiples(&mut sum, [2, 3], &[4, 5], &[6, 1]);
    /// assert_eq!(sum, [6, 1]);
    /// ```
    pub fn add_two_multiples(&self, sum: &mut [u64], [f, g]: [u64; 2], a: &[u64], b: &[u64]) {
        if self.shift == 0 {
            self.add_multiple(sum, f, a);
            return self.add_multiple(sum, g, b);
        }
        for ((sum, &a), &b) in sum.iter_mut().zip(a).zip(b) {
            // 2 (n - 1)^2 + n - 1 is below n * 2^64, because n is below 2^63.
            let products = u128::from(f) * u128::from(a) + u128::from(g) * u128::from(b);
            *sum = self.reduce_below(products + u128::from(*sum));
        }
    }

    /// Multiplies each `row[i]` with `factor`.
    pub fn scale(&self, row: &mut [u64], factor: u64) {
        if self.shift == 0 {
            for x in row {
                *x = self.mul(*x, factor);
            }
            return;
        }
        let factor = self.fixed(factor);
        for x in row {
            *x = self.mul_fixed(*x, factor);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{MODULI, residues};
    use sorrel_base::Random;

    fn wide(a: u64, b: u64) -> u128 {
        u128::from(a) * u128::from(b)
    }

    fn moduli() -> impl Iterator<Item = Modulus> {
        MODULI.into_iter().map(|n| Modulus::new(n).unwrap())
    }

    fn check_words(m: &Modulus, x: u64, y: u64) {
        let n = m.value;
        let slow = |x: u128| (x % u128::from(n)) as u64;
        assert_eq!(m.reduce(x), x % n);
        for large in [wide(x, y), u128::MAX - u128::from(x)] {
            assert_eq!(m.reduce_wide(large), slow(large));
        }
        assert_eq!(m.reduce_signed(x as i64), i128::from(x as i64).rem_euclid(n.into()) as u64);
        let number = u128::from(x % n) << 64 | u128::from(y);
        assert_eq!(m.div_rem_wide(x % n, y), ((number / u128::from(n)) as u64, slow(number)));
        if m.shift > 0 {
            assert_eq!(m.mul_fixed(x, m.fixed(y % n)), slow(wide(x, y % n)));
        }
    }

    fn check_residues(m: &Modulus, a: u64, b: u64) {
        let slow = |x: u128| (x % u128::from(m.value)) as u64;
        assert_eq!(m.add(a, b), slow(u128::from(a) + u128::from(b)));
        assert_eq!(m.add(m.sub(a, b), b), a);
        assert_eq!(m.add(m.negate(a), a), 0);
        assert_eq!(m.mul(a, b), slow(wide(a, b)));
        assert_eq!(m.mul_add(a, b, a), slow(wide(a, b) + u128::from(a)));
    }

    #[test]
    fn agrees_with_division() {
        let mut random = Random::new(1);
        for m in moduli() {
            // The largest residues are where carries get lost.
            check_residues(&m, m.value - 1, m.value - 1);
            for _ in 0..400 {
                let (x, y) = (random.word(), random.word());
                check_words(&m, x, y);
                check_residues(&m, x % m.value, y % m.value);
            }
        }
    }

    fn check_inverse(m: &Modulus, a: u64) {
        let divides_both = |d: u64| a.is_multiple_of(d) && m.value.is_multiple_of(d);
        match m.inverse(a) {
            Ok(b) => assert_eq!(m.mul(a, b), 1 % m.value),
            Err(_) if a == 0 => {}
            Err(_) => assert!((2..=a).any(divides_both), "{a} mod {}", m.value),
        }
    }

    #[test]
    fn inverses_and_powers() {
        let mut random = Random::new(2);
        for m in moduli() {
            for _ in 0..100 {
                let (a, e) = (random.word() % m.value, random.word() % 20);
                check_inverse(&m, a);
                assert_eq!(m.power(a, e), (0..e).fold(1 % m.value, |x, _| m.mul(x, a)));
                let rest = m.power(a, u64::MAX - e);
                assert_eq!(m.mul(rest, m.power(a, e)), m.power(a, u64::MAX));
            }
        }
        assert!(Modulus::new(0).is_err());
        assert!(Modulus::new(10).unwrap().inverse(4).is_err());
        assert_eq!(Modulus::new(10).unwrap().inverse(0), Err(Error::DivisionByZero));
    }

    fn check_lists(m: &Modulus, a: &[u64], b: &[u64], factor: u64) {
        let slow = a.iter().zip(b).fold(0, |sum, (&a, &b)| m.add(sum, m.mul(a, b)));
        assert_eq!(m.dot(a, b), slow, "{} numbers mod {}", a.len(), m.value);
        let (mut sum, mut scaled) = (b.to_vec(), b.to_vec());
        m.add_multiple(&mut sum, factor, a);
        m.scale(&mut scaled, factor);
        let mut both = a.to_vec();
        m.add_two_multiples(&mut both, [factor, m.value - 1], a, b);
        for i in 0..a.len() {
            assert_eq!(sum[i], m.add(b[i], m.mul(a[i], factor)));
            assert_eq!(scaled[i], m.mul(b[i], factor));
            assert_eq!(both[i], m.sub(m.add(a[i], m.mul(a[i], factor)), b[i]));
        }
    }

    #[test]
    fn lists() {
        let mut random = Random::new(3);
        for m in moduli() {
            for length in [0, 1, 2, 3, 31, 64, 65, 200, 1000] {
                let a = residues(&mut random, length, m.value, length < 200);
                let b = residues(&mut random, length, m.value, length < 100 || length == 1000);
                check_lists(&m, &a, &b, random.word() % m.value);
            }
        }
    }
}
