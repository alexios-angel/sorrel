//! Whether an integer is prime, and the primes next to a number.

use crate::sieve::Primes;
use crate::strong::{passes_base, passes_bpsw};
use crate::word::DIVISORS;
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_word::{Modulus, is_prime};

/// What a test found out about a number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Primality {
    /// It is below 2, or it has a factor other than 1 and itself.
    Composite,
    /// It is prime, and that was proven.
    Prime,
    /// It passed the test of Baillie, Pomerance, Selfridge and Wagstaff, but no proof was found. No
    /// composite number is known that passes this test, but that is no proof.
    ProbablePrime,
}

/// The first 13 primes, as bases of the strong test.
const BASES: [i64; 13] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41];

/// The smallest number that passes the strong test to all of [`BASES`] without being prime
/// (Sorenson and Webster, "Strong pseudoprimes to twelve prime bases", Mathematics of Computation
/// 86, 2017). Every number below it that passes them is prime.
const PROVEN_BELOW: u128 = 3_317_044_064_679_887_385_961_981;

/// Whether a number is prime, with a proof where one is cheap.
///
/// Words are proven by the test of Baillie, Pomerance, Selfridge and Wagstaff. Longer numbers that
/// pass it are proven below 3317044064679887385961981 by the first 13 primes as bases of the strong
/// test. Above that the answer is [`Primality::ProbablePrime`].
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_prime::{Primality, primality};
/// let test = |n: &Integer| primality(n, &Limits::none()).unwrap();
/// assert_eq!(test(&(Integer::from(2).power(79) - 1)), Primality::Composite);
/// assert_eq!(test(&(Integer::from(2).power(64) + 13)), Primality::Prime);
/// assert_eq!(test(&(Integer::from(2).power(127) - 1)), Primality::ProbablePrime);
/// ```
pub fn primality(n: &Integer, limits: &Limits) -> Result<Primality> {
    let found = probable_primality(n, limits)?;
    if found != Primality::ProbablePrime || n >= &Integer::from(PROVEN_BELOW) {
        return Ok(found);
    }
    // The test of Baillie, Pomerance, Selfridge and Wagstaff did base 2 already.
    for base in &BASES[1..] {
        if !passes_base(n, &Integer::from(*base), limits)? {
            return Ok(Primality::Composite);
        }
    }
    Ok(Primality::Prime)
}

/// The test of Baillie, Pomerance, Selfridge and Wagstaff: the strong test to base 2 and the strong
/// Lucas test with Selfridge's parameters (Baillie and Wagstaff, "Lucas pseudoprimes", Mathematics
/// of Computation 35, 1980). Below 2^64 that is a proof, and above it the answer is
/// [`Primality::ProbablePrime`] at best.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_prime::{Primality, probable_primality};
/// let test = |n: &Integer| probable_primality(n, &Limits::none()).unwrap();
/// let p = Integer::from(2).power(89) - 1;
/// assert_eq!(test(&p), Primality::ProbablePrime);
/// assert_eq!(test(&(&p * &p)), Primality::Composite);
/// assert_eq!(test(&Integer::from(97)), Primality::Prime);
/// ```
pub fn probable_primality(n: &Integer, limits: &Limits) -> Result<Primality> {
    if let Some(word) = n.to_u64() {
        return Ok(if is_prime(word) { Primality::Prime } else { Primality::Composite });
    }
    let passes =
        !n.is_negative() && !n.is_even() && !has_small_factor(n)? && passes_bpsw(n, limits)?;
    Ok(if passes { Primality::ProbablePrime } else { Primality::Composite })
}

/// Whether a number has an odd prime factor below 2048.
fn has_small_factor(n: &Integer) -> Result<bool> {
    // Five primes below 2^11 fit into one word, and give one remainder of the long number.
    for group in DIVISORS.chunks(5) {
        let rest = n.modulo_word(&Modulus::new(group.iter().map(|d| d.0).product())?);
        if group.iter().any(|d| rest.is_multiple_of(d.0)) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The smallest prime above `n`, or nothing from the largest prime below 2^64 on.
///
/// ```
/// use sorrel_prime::next_prime_word;
/// assert_eq!(next_prime_word(13), Some(17));
/// assert_eq!(next_prime_word(u64::MAX - 59), Some(u64::MAX - 58));
/// assert_eq!(next_prime_word(u64::MAX - 58), None);
/// ```
#[must_use]
pub fn next_prime_word(n: u64) -> Option<u64> {
    // The range is long, and its numbers are tested one by one.
    let mut primes = Primes::new(n.checked_add(1)?, u64::MAX, &Limits::none());
    primes.next().and_then(Result::ok)
}

/// The largest prime below `n`, or nothing for 2 and below.
///
/// ```
/// use sorrel_prime::previous_prime_word;
/// assert_eq!(previous_prime_word(13), Some(11));
/// assert_eq!(previous_prime_word(u64::MAX), Some(u64::MAX - 58));
/// assert_eq!(previous_prime_word(2), None);
/// ```
#[must_use]
pub fn previous_prime_word(n: u64) -> Option<u64> {
    let mut high = n;
    while high > 2 {
        // So many numbers nearly always hold a prime. If not, the ones below come next.
        let low = high.saturating_sub(4096);
        if let Some(p) = Primes::new(low, high, &Limits::none()).flatten().last() {
            return Some(p);
        }
        high = low;
    }
    None
}

/// So many odd numbers are sieved at a time when looking for a probable prime.
const WINDOW: usize = 2048;

/// The smallest number above `n` that passes the test of Baillie, Pomerance, Selfridge and
/// Wagstaff. Below 2^64 it is the next prime.
///
/// The odd numbers after n are sieved with the small primes first, so that few are tested. The
/// bound for those primes grows with the square of the size of n, as the cost of a test does
/// roughly.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_prime::next_probable_prime;
/// let n = Integer::from(10).power(30);
/// assert_eq!(next_probable_prime(&n, &Limits::none()), Ok(n + 57));
/// ```
pub fn next_probable_prime(n: &Integer, limits: &Limits) -> Result<Integer> {
    if n.is_negative() {
        return Ok(Integer::from(2));
    }
    if let Some(p) = n.to_u64().and_then(next_prime_word) {
        return Ok(Integer::from(p));
    }
    let primes = sieving_primes(n, limits)?;
    let mut start = if n.is_even() { n + 1 } else { n + 2 };
    loop {
        let places = survivors(&start, &primes, limits)?;
        if let Some(p) = passing(&start, places.into_iter(), limits)? {
            return Ok(p);
        }
        start += 2 * WINDOW as i64;
    }
}

/// The largest number below `n` that passes the test of Baillie, Pomerance, Selfridge and
/// Wagstaff, or nothing when there is none, which is below 3. Below 2^64 it is the prime before n.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_prime::previous_probable_prime;
/// let n = Integer::from(10).power(30);
/// assert_eq!(previous_probable_prime(&n, &Limits::none()), Ok(Some(n - 11)));
/// ```
pub fn previous_probable_prime(n: &Integer, limits: &Limits) -> Result<Option<Integer>> {
    if let Some(word) = n.to_u64() {
        return Ok(previous_prime_word(word).map(Integer::from));
    }
    if n.is_negative() {
        return Ok(None);
    }
    let primes = sieving_primes(n, limits)?;
    let mut high = if n.is_even() { n - 1 } else { n - 2 };
    loop {
        // The window reaches down from the highest odd number that is left.
        let low = &high - 2 * (WINDOW as i64 - 1);
        let places = survivors(&low, &primes, limits)?;
        if let Some(p) = passing(&low, places.into_iter().rev(), limits)? {
            return Ok(Some(p));
        }
        high = low - 2;
    }
}

/// The primes that the odd numbers next to a number are sieved with first, so that few of them are
/// tested. The bound grows with the square of the size of n, as the cost of one test does roughly.
fn sieving_primes(n: &Integer, limits: &Limits) -> Result<Vec<u64>> {
    let bound = (n.bits().saturating_mul(n.bits()) / 4).clamp(1 << 10, 1 << 20);
    Primes::new(3, bound as u64, limits).collect()
}

/// The first of the odd numbers start + 2k at the given places that passes the test, if one does.
fn passing(
    start: &Integer,
    places: impl Iterator<Item = usize>,
    limits: &Limits,
) -> Result<Option<Integer>> {
    for k in places {
        let candidate = start + 2 * k as i64;
        // A candidate below 2^64 is answered with a proof, which counts here as well.
        if probable_primality(&candidate, limits)? != Primality::Composite {
            return Ok(Some(candidate));
        }
    }
    Ok(None)
}

/// The places k of the odd numbers start + 2k of a window that have no factor among the primes,
/// which are odd, below 2^20, and below `start`.
fn survivors(start: &Integer, primes: &[u64], limits: &Limits) -> Result<Vec<usize>> {
    let mut is_left = vec![true; WINDOW];
    // Three primes below 2^20 fit into one word, and give one remainder of the long number.
    for (i, group) in primes.chunks(3).enumerate() {
        if i % 64 == 0 {
            limits.check()?;
        }
        let rest = start.modulo_word(&Modulus::new(group.iter().product())?);
        for &p in group {
            // start + 2k is a multiple of p for 2k = -start modulo p, and (p + 1) / 2 is 1 / 2.
            let first = (p - rest % p) * (p + 1) / 2 % p;
            (first as usize..WINDOW).step_by(p as usize).for_each(|k| is_left[k] = false);
        }
    }
    Ok((0..WINDOW).filter(|&k| is_left[k]).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Random;

    const NONE: Limits = Limits::none();
    /// The largest prime below 2^64.
    const LAST_WORD_PRIME: u64 = 18_446_744_073_709_551_557;

    #[test]
    fn mersenne_and_fermat_numbers() {
        let two = Integer::from(2);
        let composite = [67, 71, 73, 79, 83, 97, 101, 103, 109, 113, 131, 137, 139, 149];
        let fermat = [64, 128, 256].map(|k| two.power(k) + 1);
        for n in composite.map(|p| two.power(p) - 1).iter().chain(&fermat) {
            assert_eq!(probable_primality(n, &NONE), Ok(Primality::Composite), "{n}");
        }
        for p in [89, 107, 127, 521, 607, 1279] {
            let n = two.power(p) - 1;
            assert_eq!(probable_primality(&n, &NONE), Ok(Primality::ProbablePrime), "2^{p} - 1");
            assert_eq!(probable_primality(&(&n * &n), &NONE), Ok(Primality::Composite));
            assert_eq!(probable_primality(&(&n * 1_000_003), &NONE), Ok(Primality::Composite));
        }
        assert_eq!(probable_primality(&Integer::from(-7), &NONE), Ok(Primality::Composite));
        assert_eq!(probable_primality(&two.power(100), &NONE), Ok(Primality::Composite));
    }

    #[test]
    fn proofs_with_thirteen_bases() {
        // The smallest strong pseudoprimes to the first 12 and to the first 13 primes.
        let twelve = Integer::from(318_665_857_834_031_151_167_461u128);
        let thirteen = Integer::from(PROVEN_BELOW);
        let passes = |n: &Integer, b: &i64| passes_base(n, &Integer::from(*b), &NONE).unwrap();
        assert!(BASES[..12].iter().all(|b| passes(&twelve, b)) && !passes(&twelve, &41));
        assert!(BASES.iter().all(|b| passes(&thirteen, b)));
        assert_eq!(primality(&thirteen, &NONE), Ok(Primality::Composite));
        let below = next_probable_prime(&(&thirteen - 1000), &NONE).unwrap();
        assert_eq!(primality(&below, &NONE), Ok(Primality::Prime));
        let above = next_probable_prime(&thirteen, &NONE).unwrap();
        assert_eq!(primality(&above, &NONE), Ok(Primality::ProbablePrime));
    }

    #[test]
    fn next_primes_of_words() {
        let mut random = Random::new(5);
        for _ in 0..300 {
            let n = random.word() >> random.below(64);
            let next = (n < LAST_WORD_PRIME).then(|| (n + 1..).find(|&m| is_prime(m))).flatten();
            assert_eq!(next_prime_word(n), next, "{n}");
            assert_eq!(previous_prime_word(n), (2..n).rev().find(|&m| is_prime(m)), "{n}");
        }
        for (n, next, previous) in [(0, 2, None), (1, 2, None), (2, 3, None), (3, 5, Some(2))] {
            assert_eq!((next_prime_word(n), previous_prime_word(n)), (Some(next), previous));
        }
        assert_eq!(next_prime_word(LAST_WORD_PRIME - 1), Some(LAST_WORD_PRIME));
        assert_eq!(previous_prime_word(u64::MAX), Some(LAST_WORD_PRIME));
    }

    #[test]
    fn previous_probable_primes_of_long_numbers() {
        let two = Integer::from(2);
        let previous = |n: &Integer| previous_probable_prime(n, &NONE).unwrap().unwrap();
        // Nothing lies between the largest prime below 2^64 and the smallest one above it.
        assert_eq!(previous(&(two.power(64) + 13)), Integer::from(LAST_WORD_PRIME));
        let n = two.power(200);
        let p = previous(&n);
        let mut between = (1..).map(|k| &n - k).take_while(|m| m > &p);
        assert!(between.all(|m| probable_primality(&m, &NONE) == Ok(Primality::Composite)));
        assert_eq!(probable_primality(&p, &NONE), Ok(Primality::ProbablePrime));
        assert_eq!(previous_probable_prime(&Integer::from(-5), &NONE), Ok(None));
    }

    #[test]
    fn next_probable_primes_of_long_numbers() {
        let two = Integer::from(2);
        let next = |n: &Integer| next_probable_prime(n, &NONE).unwrap();
        assert_eq!(next(&Integer::from(LAST_WORD_PRIME)), two.power(64) + 13);
        assert_eq!(next(&two.power(200)), two.power(200) + 235);
        assert_eq!(next(&Integer::from(-5)), two);
        // Every number in between, tested one by one.
        let mut random = Random::new(7);
        for bits in [65, 100, 300] {
            // A number of exactly so many bits.
            let digits = random.digits(bits / 64 + 1, 0);
            let low = &Integer::from_digits(false, &digits) >> (64 * digits.len() + 1 - bits);
            let n = two.power(bits as u64 - 1) + low;
            let p = next(&n);
            let mut between = (1..).map(|k| &n + k).take_while(|m| m < &p);
            assert!(between.all(|m| probable_primality(&m, &NONE) == Ok(Primality::Composite)));
            assert_eq!(probable_primality(&p, &NONE), Ok(Primality::ProbablePrime));
        }
    }
}
