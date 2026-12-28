//! Which numbers of one word are prime.

use crate::{Modulus, Montgomery};

/// Odd primes below this are tried as divisors before the test. Each one more costs about a cycle for
/// the numbers that are left, and spares the test for one in p of them. On random odd numbers of 64
/// bits, 2048 was faster than 64, 256, 512 and 1024.
const TRIAL: u64 = 2048;

/// Whether a small number is prime, by trial division. This is for the tables below.
const fn is_small_prime(n: u64) -> bool {
    let mut d = 2;
    while d * d <= n {
        if n.is_multiple_of(d) {
            return false;
        }
        d += 1;
    }
    n >= 2
}

/// The primes below [`TRIAL`], one bit each.
const SMALL: [u64; TRIAL as usize / 64] = {
    let mut bits = [0; TRIAL as usize / 64];
    let mut n = 0;
    while n < TRIAL {
        if is_small_prime(n) {
            bits[n as usize / 64] |= 1 << (n % 64);
        }
        n += 1;
    }
    bits
};

const fn count_odd_primes(below: u64) -> usize {
    let (mut count, mut n) = (0, 3);
    while n < below {
        count += is_small_prime(n) as usize;
        n += 2;
    }
    count
}

/// For each odd prime p below [`TRIAL`], its inverse modulo 2^64 and (2^64 - 1) / p. A word is a
/// multiple of p if and only if its product with the inverse is at most that quotient (Granlund and
/// Montgomery, "Division by invariant integers using multiplication", 1994).
const DIVISORS: [(u64, u64); count_odd_primes(TRIAL)] = {
    let mut table = [(0, 0); count_odd_primes(TRIAL)];
    let (mut i, mut p) = (0, 3);
    while i < table.len() {
        if is_small_prime(p) {
            // Newton's method doubles the number of right bits in each step, and p is its own inverse
            // modulo 8.
            let mut inverse = p;
            let mut step = 0;
            while step < 5 {
                inverse = inverse.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inverse)));
                step += 1;
            }
            table[i] = (inverse, u64::MAX / p);
            i += 1;
        }
        p += 2;
    }
    table
};

/// Whether an odd number has a prime factor below [`TRIAL`].
#[inline]
pub(crate) fn has_small_factor(n: u64) -> bool {
    DIVISORS.iter().any(|&(inverse, most)| n.wrapping_mul(inverse) <= most)
}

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
    if n < TRIAL {
        return SMALL[n as usize / 64] >> (n % 64) & 1 == 1;
    }
    if n.is_multiple_of(2) || has_small_factor(n) {
        return false;
    }
    if n < TRIAL * TRIAL {
        return true;
    }
    // An odd n always has a form.
    Montgomery::new(n).is_ok_and(|field| passes_base_two(&field) && passes_lucas(&field))
}

/// The strong test to base 2 (Miller 1976, Rabin 1980).
fn passes_base_two(field: &Montgomery) -> bool {
    let n = field.modulus();
    let twos = (n - 1).trailing_zeros();
    let odd = (n - 1) >> twos;
    let (one, minus_one) = (field.one(), n - field.one());
    // Powers of two need only squares and doubling.
    let mut x = one;
    for place in (0..64 - odd.leading_zeros()).rev() {
        x = field.mul(x, x);
        if odd >> place & 1 == 1 {
            x = field.add(x, x);
        }
    }
    if x == one || x == minus_one {
        return true;
    }
    (1..twos).any(|_| {
        x = field.mul(x, x);
        x == minus_one
    })
}

/// Selfridge's parameters D and Q = (1 - D) / 4 in Montgomery's form: the first D in 5, -7, 9, -11, ...
/// that is no square modulo n. A square n has none.
fn selfridge(field: &Montgomery) -> Option<(u64, u64)> {
    let n = field.modulus();
    let (mut size, mut is_negative) = (5u64, false);
    loop {
        let sign = if is_negative && n % 4 == 3 { -1 } else { 1 };
        match (sign * jacobi(size, n), is_negative) {
            (-1, true) => {
                return Some((n - field.enter(size), field.enter(size.div_ceil(4))));
            }
            (-1, false) => return Some((field.enter(size), n - field.enter(size / 4))),
            (0, _) if size < n => return None,
            _ => {}
        }
        if size == 21 && is_square(n) {
            return None;
        }
        (size, is_negative) = (size + 2, !is_negative);
    }
}

/// The strong test with Lucas sequences (Baillie and Wagstaff, "Lucas pseudoprimes", 1980), where P
/// is 1.
fn passes_lucas(field: &Montgomery) -> bool {
    let Some((d, q)) = selfridge(field) else { return false };
    let n = field.modulus();
    // The sequences U and V at the odd part of n + 1, one bit after the other.
    let twos = (!n).trailing_zeros();
    let odd = (n >> twos) + 1;
    let (mut u, mut v, mut power) = (field.one(), field.one(), q);
    for bit in (0..63 - odd.leading_zeros()).rev() {
        u = field.mul(u, v);
        v = field.sub(field.mul(v, v), field.add(power, power));
        power = field.mul(power, power);
        if odd >> bit & 1 == 1 {
            (u, v) = (field.half(field.add(u, v)), field.half(field.add(field.mul(d, u), v)));
            power = field.mul(power, q);
        }
    }
    if u == 0 || v == 0 {
        return true;
    }
    (1..twos).any(|_| {
        v = field.sub(field.mul(v, v), field.add(power, power));
        power = field.mul(power, power);
        v == 0
    })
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
        // Past the square of the last divisor, so that the test itself is checked too.
        const LIMIT: usize = (TRIAL * TRIAL) as usize + 50_000;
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
        let field = |n: u64| Montgomery::new(n).unwrap();
        assert!(pseudoprimes.iter().all(|&n| passes_base_two(&field(n))));
        assert!(lucas.iter().all(|&n| passes_lucas(&field(n))));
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
