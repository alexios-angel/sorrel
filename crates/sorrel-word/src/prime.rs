//! Which numbers of one word are prime.

use crate::Modulus;

/// The odd primes below 60, one bit each: bit k stands for 2 * k + 1.
const SMALL: u64 = {
    let mut bits = 0;
    let mut n = 3;
    while n < 60 {
        let mut d = 3;
        while n % d != 0 {
            d += 2;
        }
        if d == n {
            bits |= 1 << (n / 2);
        }
        n += 2;
    }
    bits
};

/// Whether `n` is prime. This is a proof, not a guess.
///
/// It is the test of Baillie, Pomerance, Selfridge and Wagstaff. Feitsma and Galway listed all numbers
/// below 2^64 that pass its first half by mistake (2013), and none of them passes the second one.
///
/// ```
/// use sorrel_word::is_prime;
/// assert!(is_prime(2) && is_prime(18_446_744_073_709_551_557));
/// assert!(!is_prime(1) && !is_prime(3_215_031_751));
/// ```
#[must_use]
pub fn is_prime(n: u64) -> bool {
    if n < 60 {
        return n == 2 || (n % 2 == 1 && SMALL >> (n / 2) & 1 == 1);
    }
    // Two products of small primes find most of the composite numbers.
    const FIRST: u64 = 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 47 * 53;
    if n.is_multiple_of(2) || shares_a_factor(n, FIRST) {
        return false;
    }
    n < 59 * 59 || Test::new(n).is_some_and(|test| test.passes_base_two() && test.passes_lucas())
}

/// Whether two odd numbers have a common factor: Stein's algorithm, which needs no division.
fn shares_a_factor(n: u64, primes: u64) -> bool {
    let (mut a, mut b) = (primes, n % primes);
    if b == 0 {
        return true;
    }
    b >>= b.trailing_zeros();
    while a != b {
        let difference = a.abs_diff(b);
        b = a.min(b);
        a = difference >> difference.trailing_zeros();
    }
    a != 1
}

/// Arithmetic modulo an odd `n` in Montgomery's form, where each `x` stands for `x / 2^64`.
/// (Montgomery, "Modular multiplication without trial division", 1985.)
#[derive(Clone, Copy)]
pub(crate) struct Test {
    n: u64,
    /// The inverse of -n modulo 2^64.
    inverse: u64,
    /// What stands for 1.
    one: u64,
}

impl Test {
    pub fn new(n: u64) -> Option<Test> {
        if n.is_multiple_of(2) || n < 3 {
            return None;
        }
        // Each step of Newton's method doubles the number of right bits. An odd n is its own inverse
        // modulo 8.
        let mut inverse = n;
        for _ in 0..5 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(n.wrapping_mul(inverse)));
        }
        Some(Test { n, inverse: inverse.wrapping_neg(), one: (u64::MAX % n + 1) % n })
    }

    #[inline(always)]
    fn mul(&self, a: u64, b: u64) -> u64 {
        let product = u128::from(a) * u128::from(b);
        let times = (product as u64).wrapping_mul(self.inverse);
        let cancel = u128::from(times) * u128::from(self.n);
        // The low halves cancel each other. Only their carry is left, unless both are zero.
        let (sum, over) = ((product >> 64) as u64)
            .overflowing_add((cancel >> 64) as u64 + u64::from(product as u64 != 0));
        if over || sum >= self.n { sum.wrapping_sub(self.n) } else { sum }
    }

    #[inline(always)]
    fn add(&self, a: u64, b: u64) -> u64 {
        let (sum, over) = a.overflowing_add(b);
        if over || sum >= self.n { sum.wrapping_sub(self.n) } else { sum }
    }

    #[inline(always)]
    fn sub(&self, a: u64, b: u64) -> u64 {
        let (difference, under) = a.overflowing_sub(b);
        if under { difference.wrapping_add(self.n) } else { difference }
    }

    /// `x / 2` modulo n.
    #[inline(always)]
    fn half(&self, x: u64) -> u64 {
        (x >> 1) + if x & 1 == 1 { (self.n >> 1) + 1 } else { 0 }
    }

    /// What stands for a small number.
    fn small(&self, x: u64) -> u64 {
        let (mut double, mut sum, mut x) = (self.one, 0, x);
        while x > 0 {
            if x & 1 == 1 {
                sum = self.add(sum, double);
            }
            double = self.add(double, double);
            x >>= 1;
        }
        sum
    }

    /// The strong test to base 2 (Miller 1976, Rabin 1980).
    fn passes_base_two(&self) -> bool {
        let twos = (self.n - 1).trailing_zeros();
        let odd = (self.n - 1) >> twos;
        let minus_one = self.n - self.one;
        // Powers of two need only squares and doubling.
        let mut x = self.one;
        for bit in (0..64 - odd.leading_zeros()).rev() {
            x = self.mul(x, x);
            if odd >> bit & 1 == 1 {
                x = self.add(x, x);
            }
        }
        if x == self.one || x == minus_one {
            return true;
        }
        (1..twos).any(|_| {
            x = self.mul(x, x);
            x == minus_one
        })
    }

    /// Selfridge's parameters D and Q = (1 - D) / 4: the first D in 5, -7, 9, -11, ... that is no square
    /// modulo n. A square n has none.
    fn selfridge(&self) -> Option<(u64, u64)> {
        let (mut size, mut is_negative) = (5u64, false);
        loop {
            let sign = if is_negative && self.n % 4 == 3 { -1 } else { 1 };
            match (sign * jacobi(size, self.n), is_negative) {
                (-1, true) => {
                    return Some((self.n - self.small(size), self.small(size.div_ceil(4))));
                }
                (-1, false) => return Some((self.small(size), self.n - self.small(size / 4))),
                (0, _) if size < self.n => return None,
                _ => {}
            }
            if size == 21 && is_square(self.n) {
                return None;
            }
            (size, is_negative) = (size + 2, !is_negative);
        }
    }

    /// The strong test with Lucas sequences (Baillie and Wagstaff, "Lucas pseudoprimes", 1980), where P
    /// is 1.
    fn passes_lucas(&self) -> bool {
        let Some((d, q)) = self.selfridge() else { return false };
        // The sequences U and V at the odd part of n + 1, one bit after the other.
        let twos = (!self.n).trailing_zeros();
        let odd = (self.n >> twos) + 1;
        let (mut u, mut v, mut power) = (self.one, self.one, q);
        for bit in (0..63 - odd.leading_zeros()).rev() {
            u = self.mul(u, v);
            v = self.sub(self.mul(v, v), self.add(power, power));
            power = self.mul(power, power);
            if odd >> bit & 1 == 1 {
                (u, v) = (self.half(self.add(u, v)), self.half(self.add(self.mul(d, u), v)));
                power = self.mul(power, q);
            }
        }
        if u == 0 || v == 0 {
            return true;
        }
        (1..twos).any(|_| {
            v = self.sub(self.mul(v, v), self.add(power, power));
            power = self.mul(power, power);
            v == 0
        })
    }
}

/// The Jacobi symbol (a / n) for an odd n.
///
/// ```
/// use sorrel_word::jacobi;
/// assert_eq!([1, 2, 3, 4, 5, 6, 7].map(|a| jacobi(a, 7)), [1, 1, -1, 1, -1, -1, 0]);
/// ```
#[must_use]
pub fn jacobi(a: u64, n: u64) -> i32 {
    debug_assert!(n % 2 == 1);
    let (mut a, mut n, mut sign) = (a % n, n, 1);
    while a != 0 {
        let twos = a.trailing_zeros();
        a >>= twos;
        if twos % 2 == 1 && matches!(n % 8, 3 | 5) {
            sign = -sign;
        }
        if a % 4 == 3 && n % 4 == 3 {
            sign = -sign;
        }
        (a, n) = (n % a, a);
    }
    if n == 1 { sign } else { 0 }
}

fn is_square(n: u64) -> bool {
    let root = n.isqrt();
    root * root == n
}

/// The smallest number whose powers give every nonzero residue modulo the prime `p`.
///
/// ```
/// use sorrel_word::{Modulus, primitive_root};
/// assert_eq!(primitive_root(&Modulus::new(41).unwrap(), &[2, 5]), 6);
/// ```
///
/// The caller names the primes that divide p - 1.
#[must_use]
pub fn primitive_root(p: &Modulus, factors: &[u64]) -> u64 {
    let order = p.value() - 1;
    let is_generator = |&g: &u64| factors.iter().all(|&q| p.power(g, order / q) != 1);
    if order == 1 { 1 } else { (2..p.value()).find(is_generator).unwrap_or(1) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn agrees_with_a_sieve() {
        const LIMIT: usize = 200_000;
        let mut is_composite = vec![false; LIMIT];
        is_composite[0] = true;
        is_composite[1] = true;
        for n in 2..LIMIT {
            if !is_composite[n] {
                (n.saturating_mul(n)..LIMIT).step_by(n).for_each(|k| is_composite[k] = true);
            }
            assert_eq!(is_prime(n as u64), !is_composite[n], "{n}");
        }
    }

    #[test]
    fn hard_numbers() {
        // The smallest numbers that pass the strong test to the first 1, 2, 3, ... prime bases.
        let pseudoprimes = [
            2047,
            1_373_653,
            25_326_001,
            3_215_031_751,
            2_152_302_898_747,
            3_474_749_660_383,
            341_550_071_728_321,
            3_825_123_056_546_413_051,
        ];
        // Strong Lucas pseudoprimes: they pass the second half of the test alone.
        let lucas = [5459, 5777, 10877, 16109, 18971, 22499, 24569, 25199, 40309, 58519];
        for n in pseudoprimes.into_iter().chain(lucas) {
            assert!(!is_prime(n), "{n}");
        }
        assert!(pseudoprimes.iter().all(|&n| Test::new(n).unwrap().passes_base_two()));
        assert!(lucas.iter().all(|&n| Test::new(n).unwrap().passes_lucas()));
        let primes = [
            18_446_744_073_709_551_557,
            18_446_744_073_709_551_533,
            (1 << 61) - 1,
            4_611_686_018_427_387_847,
            9_223_372_036_854_775_783,
            9_223_372_036_854_775_837,
        ];
        assert!(primes.into_iter().all(is_prime));
        // Squares of primes, and products of two primes that are close to each other.
        for (p, q) in
            [(4_294_967_291u64, 4_294_967_291), (4_294_967_291, 4_294_967_279), (3511, 3511)]
        {
            assert!(!is_prime(p * q));
        }
    }

    #[test]
    fn jacobi_is_multiplicative_and_euler_is_right() {
        for p in [3u64, 5, 7, 11, 101, 1_000_003] {
            let m = Modulus::new(p).unwrap();
            for a in 0..p.min(200) {
                let euler = match m.power(a, (p - 1) / 2) {
                    0 => 0,
                    1 => 1,
                    _ => -1,
                };
                assert_eq!(jacobi(a, p), euler, "({a} / {p})");
                assert_eq!(jacobi(a, p * 9), if a % 3 == 0 { 0 } else { euler });
            }
        }
    }
}
