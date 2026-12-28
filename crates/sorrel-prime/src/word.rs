//! The prime factors of numbers of one word.

use crate::sieve::Primes;
use sorrel_base::{Error, Limits, Result};
use sorrel_word::{Montgomery, is_prime};

/// Odd primes below this are tried as divisors first. The rest of the number is then prime when it
/// is below the square of this bound.
const TRIAL: u64 = 2048;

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

const fn count_odd_primes(below: u64) -> usize {
    let (mut count, mut n) = (0, 3);
    while n < below {
        count += is_small_prime(n) as usize;
        n += 2;
    }
    count
}

/// Each odd prime p below [`TRIAL`], its inverse modulo 2^64, and (2^64 - 1) / p. A word n is a
/// multiple of p if and only if n times the inverse is at most that quotient, and then the product is
/// n / p (Granlund and Montgomery, "Division by invariant integers using multiplication", 1994).
pub(crate) const DIVISORS: [(u64, u64, u64); count_odd_primes(TRIAL)] = {
    let mut table = [(0, 0, 0); count_odd_primes(TRIAL)];
    let (mut i, mut p) = (0, 3);
    while i < table.len() {
        if is_small_prime(p) {
            // Each step of Newton's method doubles the right bits, and p is its own inverse modulo 8.
            let (mut inverse, mut step) = (p, 0);
            while step < 5 {
                inverse = inverse.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inverse)));
                step += 1;
            }
            table[i] = (p, inverse, u64::MAX / p);
            i += 1;
        }
        p += 2;
    }
    table
};

/// So many differences are multiplied together before one gcd with n.
const BATCH: u64 = 128;
/// After this many steps of one sequence, the next one is tried.
const STEPS: u64 = 1 << 20;
/// After this many sequences without a factor, trial division finishes the work. That has never been
/// needed, but it is sure to end.
const SEQUENCES: u64 = 64;

/// The prime factors of a word and their exponents, the smallest first. Zero has none.
///
/// Small factors are found by trial division. A rest that is no prime is split by Pollard's rho method
/// with Brent's way of finding cycles (Brent, "An improved Monte Carlo factorization algorithm", 1980),
/// with products in Montgomery's form. Each factor is proven to be prime.
///
/// ```
/// use sorrel_prime::factor_word;
/// assert_eq!(factor_word(360), Ok(vec![(2, 3), (3, 2), (5, 1)]));
/// assert_eq!(factor_word(u64::MAX).unwrap().len(), 7);
/// assert!(factor_word(0).is_err());
/// ```
pub fn factor_word(n: u64) -> Result<Vec<(u64, u32)>> {
    if n == 0 {
        return Err(Error::invalid("0 is a multiple of every prime"));
    }
    let mut factors = Vec::new();
    let twos = n.trailing_zeros();
    if twos > 0 {
        factors.push((2, twos));
    }
    let rest = divide_out_small(n >> twos, &mut factors);
    if rest > 1 {
        let start = factors.len();
        split(rest, 1, &mut factors);
        factors[start..].sort_unstable();
        merge(&mut factors, start);
    }
    Ok(factors)
}

/// Removes the odd primes below [`TRIAL`], and gives what is left.
fn divide_out_small(mut n: u64, factors: &mut Vec<(u64, u32)>) -> u64 {
    for &(p, inverse, most) in &DIVISORS {
        let mut exponent = 0;
        while n.wrapping_mul(inverse) <= most {
            n = n.wrapping_mul(inverse);
            exponent += 1;
        }
        if exponent > 0 {
            factors.push((p, exponent));
        }
        if n < p * p {
            break;
        }
    }
    // Without a factor up to its square root, the rest is prime or 1.
    n
}

/// Adds the factors of an odd n without prime factors below [`TRIAL`], each with this exponent.
fn split(n: u64, exponent: u32, factors: &mut Vec<(u64, u32)>) {
    if n < TRIAL * TRIAL || is_prime(n) {
        return factors.push((n, exponent));
    }
    if let Some((root, power)) = perfect_power(n) {
        return split(root, exponent * power, factors);
    }
    let factor = find_factor(n);
    split(factor, exponent, factors);
    split(n / factor, exponent, factors);
}

/// The same primes, put together.
fn merge(factors: &mut Vec<(u64, u32)>, start: usize) {
    let mut kept = start;
    for i in start..factors.len() {
        if kept > start && factors[kept - 1].0 == factors[i].0 {
            factors[kept - 1].1 += factors[i].1;
        } else {
            factors[kept] = factors[i];
            kept += 1;
        }
    }
    factors.truncate(kept);
}

/// A root r and an exponent k above 1 with r^k = n. Without factors below [`TRIAL`], only squares,
/// cubes and fifth powers fit into a word, and powers of them.
fn perfect_power(n: u64) -> Option<(u64, u32)> {
    [2, 3, 5].into_iter().find_map(|k| root(n, k).map(|r| (r, k)))
}

/// The root of a degree, if it is a whole number.
fn root(n: u64, degree: u32) -> Option<u64> {
    let guess = (n as f64).powf(1.0 / f64::from(degree)).round() as u64;
    // The floating-point root is at most one away. Above the root, the power has more than 64 bits.
    let is_root = |r: u64| r.checked_pow(degree) == Some(n);
    [guess.saturating_sub(1), guess, guess + 1].into_iter().find(|&r| is_root(r))
}

/// A factor of an odd composite number that is no perfect power, above 1 and below the number.
fn find_factor(n: u64) -> u64 {
    // An odd number always has Montgomery's form.
    let Ok(field) = Montgomery::new(n) else { return trial_division(n) };
    (1..=SEQUENCES).find_map(|c| rho(&field, field.enter(c))).unwrap_or_else(|| trial_division(n))
}

/// The smallest factor of a composite number, by trial division.
fn trial_division(n: u64) -> u64 {
    let primes = Primes::new(3, n.isqrt() + 1, &Limits::none());
    primes.flatten().find(|p| n.is_multiple_of(*p)).unwrap_or(n)
}

/// A factor from the sequence of x^2 + c, or none if the sequence closes its cycle modulo all
/// factors at once.
fn rho(field: &Montgomery, c: u64) -> Option<u64> {
    let step = |x: u64| field.add(field.mul(x, x), c);
    let (mut y, mut product) = (field.one(), field.one());
    for round in 0..=STEPS.ilog2() {
        let length = 1 << round;
        let x = y;
        y = (0..length).fold(y, |y, _| step(y));
        if let Some(found) = compare(field, x, [&mut y, &mut product], length, &step) {
            return found;
        }
    }
    None
}

/// Multiplies the differences of x and the next values of y, [`BATCH`] at a time, and looks for a
/// common factor with n after each batch. Gives nothing while there is none, and then the factor, or
/// nothing inside if all factors of n came at once.
fn compare(
    field: &Montgomery,
    x: u64,
    [y, product]: [&mut u64; 2],
    length: u64,
    step: &impl Fn(u64) -> u64,
) -> Option<Option<u64>> {
    let n = field.modulus();
    let mut done = 0;
    while done < length {
        let (start, count) = (*y, BATCH.min(length - done));
        for _ in 0..count {
            *y = step(*y);
            *product = field.mul(*product, field.sub(x, *y));
        }
        match gcd(*product, n) {
            1 => done += count,
            g if g == n => return Some(one_by_one(field, x, start, count, step)),
            g => return Some(Some(g)),
        }
    }
    None
}

/// Goes through the last batch again, with a gcd after each step, because the product has all factors.
fn one_by_one(
    field: &Montgomery,
    x: u64,
    mut y: u64,
    count: u64,
    step: impl Fn(u64) -> u64,
) -> Option<u64> {
    let n = field.modulus();
    for _ in 0..count {
        y = step(y);
        match gcd(field.sub(x, y), n) {
            1 => {}
            g if g == n => return None,
            g => return Some(g),
        }
    }
    None
}

/// Stein's binary algorithm for the greatest common divisor.
fn gcd(a: u64, b: u64) -> u64 {
    if a == 0 || b == 0 {
        return a | b;
    }
    let shift = (a | b).trailing_zeros();
    let (mut a, mut b) = (a >> a.trailing_zeros(), b >> b.trailing_zeros());
    while a != b {
        let difference = a.abs_diff(b);
        b = a.min(b);
        a = difference >> difference.trailing_zeros();
    }
    a << shift
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Random;

    /// The factors multiply out to the number, and each is prime.
    fn check(n: u64) {
        let factors = factor_word(n).unwrap();
        let product = factors
            .iter()
            .try_fold(1u64, |product, &(p, e)| product.checked_mul(p.checked_pow(e)?));
        assert_eq!(product, Some(n), "{n}: {factors:?}");
        assert!(factors.iter().all(|&(p, e)| is_prime(p) && e > 0), "{n}: {factors:?}");
        assert!(factors.windows(2).all(|pair| pair[0].0 < pair[1].0), "{n}: {factors:?}");
    }

    #[test]
    fn small_numbers_completely() {
        for n in 1..100_000 {
            check(n);
        }
        assert_eq!(factor_word(1), Ok(vec![]));
        assert_eq!(factor_word(2), Ok(vec![(2, 1)]));
    }

    #[test]
    fn random_words() {
        let mut random = Random::new(1);
        for _ in 0..3000 {
            let n = random.word() >> random.below(64);
            check(n.max(1));
        }
    }

    #[test]
    fn hard_words() {
        let primes: [u64; 6] =
            [2053, 65_537, 4_294_967_291, 4_294_967_279, 1_000_003, 2_147_483_647];
        let pairs = (0..6).flat_map(|i| (i..6).map(move |j| primes[i].checked_mul(primes[j])));
        pairs.flatten().for_each(check);
        // Powers of primes above the bound for trial division, and Carmichael numbers.
        for n in [2053u64.pow(5), 65_537u64.pow(3), 4_294_967_291u64.pow(2), 2053 * 2053 * 65_537] {
            check(n);
        }
        for n in
            [561, 41_041, 825_265, 321_197_185, 5_394_826_801, 232_250_619_601, 9_746_347_772_161]
        {
            check(n);
        }
        check(u64::MAX);
        check(18_446_744_073_709_551_557);
    }

    #[test]
    fn the_last_resort_finds_the_smallest_factor() {
        assert_eq!(trial_division(4_294_967_291 * 2053), 2053);
        assert_eq!(gcd(0, 5), 5);
        assert_eq!(gcd(12, 18), 6);
    }
}
