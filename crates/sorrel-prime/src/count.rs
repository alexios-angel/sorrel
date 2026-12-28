//! How many primes there are up to a bound, and the n-th prime.

use crate::sieve::Primes;
use sorrel_base::{Error, Limits, Result};

/// The number of primes up to and including `x`.
///
/// This is Legendre's sum over the values x / k, in the form that Lucy Hedgehog gave for problem 10
/// of Project Euler in 2013. For each prime p up to the square root of x, the count S(v) of numbers
/// up to v without a prime factor below p loses S(v / p) - S(p - 1) for every v from p^2 on. It
/// takes about x^(3/4) steps and two tables of the square root of x each. Up to 10^12 that is far
/// faster than counting the primes of a sieve.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_prime::prime_count;
/// assert_eq!(prime_count(100, &Limits::none()), Ok(25));
/// assert_eq!(prime_count(10_u64.pow(10), &Limits::none()), Ok(455_052_511));
/// ```
pub fn prime_count(x: u64, limits: &Limits) -> Result<u64> {
    let root = x.isqrt();
    let size = usize::try_from(root + 1).unwrap_or(usize::MAX);
    let _room = limits.room(size.saturating_mul(2 * size_of::<u64>()))?;
    // small[v] is S(v), and large[k] is S(x / k).
    let mut small: Vec<u64> = (0..=root).map(|v| v.saturating_sub(1)).collect();
    let mut large: Vec<u64> = (0..=root).map(|k| (x / k.max(1)).saturating_sub(1)).collect();
    for p in 2..=root {
        let below = small[p as usize - 1];
        if small[p as usize] == below {
            continue;
        }
        limits.check()?;
        // The large values go first, because they need the small ones before this prime.
        sift_large(&mut large, &small, x, p);
        for v in (p * p..=root).rev() {
            small[v as usize] -= small[(v / p) as usize] - below;
        }
    }
    Ok(if x < 2 { 0 } else { large[1] })
}

/// The step of the prime p for the values x / k from p^2 on.
fn sift_large(large: &mut [u64], small: &[u64], x: u64, p: u64) {
    let (root, below) = ((small.len() - 1) as u64, small[p as usize - 1]);
    let end = (x / (p * p)).min(root);
    // For k p up to the square root, x / (k p) is a large value too.
    let split = (root / p).min(end);
    for k in 1..=split {
        large[k as usize] -= large[(k * p) as usize] - below;
    }
    for k in split + 1..=end {
        large[k as usize] -= small[(x / (k * p)) as usize] - below;
    }
}

/// The n-th prime, counted from 1.
///
/// The count up to a number below it gives a start, and a sieve counts on from there. The number is
/// n (ln n + ln ln n - 1), which is below the n-th prime from n = 2 on (Dusart, "The k-th prime is
/// greater than k(ln k + ln ln k - 1) for k >= 2", Mathematics of Computation 68, 1999). The sieve
/// ends at n (ln n + ln ln n), which is above it from n = 6 on (Rosser and Schoenfeld,
/// "Approximate formulas for some functions of prime numbers", Illinois Journal of Mathematics 6,
/// 1962).
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_prime::nth_prime;
/// assert_eq!(nth_prime(1, &Limits::none()), Ok(2));
/// assert_eq!(nth_prime(1000, &Limits::none()), Ok(7919));
/// assert!(nth_prime(0, &Limits::none()).is_err());
/// ```
pub fn nth_prime(n: u64, limits: &Limits) -> Result<u64> {
    if n == 0 {
        return Err(Error::invalid("the primes are counted from 1"));
    }
    let [low, high] = bounds(n);
    // The bound below is a theorem, so this is no guess. A mistake would be loud.
    let below = prime_count(low, limits)?;
    let mut left = n
        .checked_sub(below)
        .filter(|&left| left > 0)
        .ok_or(Error::invalid("Dusart's bound failed"))?;
    for p in Primes::new(low + 1, high, limits) {
        let p = p?;
        left -= 1;
        if left == 0 {
            return Ok(p);
        }
    }
    Err(Error::unsupported(format!("the {n}-th prime, which is above 2^64")))
}

/// A number below the n-th prime, and one above it. Both have room for errors of rounding.
fn bounds(n: u64) -> [u64; 2] {
    if n < 6 {
        return [0, 12];
    }
    let x = n as f64;
    let middle = x * (x.ln() + x.ln().ln());
    // Below 2^64 the rounding errors stay far below a millionth of x, and the bounds far apart.
    [(middle - x - x * 1e-6) as u64, (middle + x * 1e-6) as u64 + 2]
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Stop;

    const NONE: Limits = Limits::none();

    #[test]
    fn counts_agree_with_the_sieve() {
        let primes: Vec<u64> = Primes::new(0, 100_000, &NONE).map(Result::unwrap).collect();
        for x in (0..3000).chain((3000..100_000).step_by(997)) {
            let count = primes.iter().take_while(|&&p| p <= x).count() as u64;
            assert_eq!(prime_count(x, &NONE), Ok(count), "{x}");
        }
        let powers = [4, 25, 168, 1229, 9592, 78_498, 664_579, 5_761_455, 50_847_534, 455_052_511];
        for (k, count) in (1..).zip(powers) {
            assert_eq!(prime_count(10u64.pow(k), &NONE), Ok(count), "10^{k}");
        }
        assert_eq!(prime_count(10u64.pow(11), &NONE), Ok(4_118_054_813));
    }

    #[test]
    fn nth_primes_agree_with_the_sieve() {
        let primes: Vec<u64> = Primes::new(0, 100_000, &NONE).map(Result::unwrap).collect();
        for (n, &p) in (1..).zip(&primes) {
            assert_eq!(nth_prime(n, &NONE), Ok(p), "{n}");
        }
        let known =
            [(1_000_000, 15_485_863), (10_000_000, 179_424_673), (100_000_000, 2_038_074_743)];
        for (n, p) in known {
            assert_eq!(nth_prime(n, &NONE), Ok(p), "{n}");
        }
    }

    #[test]
    fn limits_stop_the_count() {
        let limits = Limits::none().with_seconds(0.0).unwrap();
        assert!(prime_count(1 << 40, &limits).is_err());
        let refusal = prime_count(u64::MAX, &Limits::none().with_bytes(1 << 20));
        assert_eq!(refusal, Err(Error::Stopped(Stop::Memory)));
    }
}
