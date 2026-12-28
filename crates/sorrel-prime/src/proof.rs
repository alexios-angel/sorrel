//! Proofs that a number above 2^64 is prime.
//!
//! The first 13 primes as bases of the strong test prove everything below
//! 3317044064679887385961981. Above that the factors of n - 1 do it: take a divisor of n - 1 that is
//! factored completely, and call it the known part. If every prime q of the known part has a base a
//! with a^(n-1) = 1 and gcd(a^((n-1)/q) - 1, n) = 1 modulo n, then every prime factor of n is one
//! more than a multiple of the known part, so n is prime as soon as that part is above its square
//! root (Brillhart, Lehmer and Selfridge, "New primality criteria and factorizations of 2^m +- 1",
//! Mathematics of Computation 29, 1975). Here n - 1 is factored completely, so the known part is all
//! of it, and larger than the square root with room to spare.
//!
//! The factors of n - 1 are found with the same methods as any other factors, and are proven prime
//! themselves, which ends because they are smaller. Above [`PROVABLE_BITS`] that costs more than it
//! is worth, and a proof is refused by name.

use crate::primality::{Primality, primality};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;

/// Up to how many bits a number is proven by the factors of n - 1. Factoring a number of this size
/// takes a few hundred milliseconds here, and it covers products of two primes of 60 digits.
pub(crate) const PROVABLE_BITS: usize = 168;

/// How many bases are tried for one prime factor of n - 1. One of the first few always works for a
/// prime, because only a factor of n - 1 divided by that prime can fail.
const BASES: u64 = 40;

/// Whether a number is prime, proven.
///
/// Numbers whose primality can neither be proven nor refuted are refused by name; `primality` gives
/// those as [`Primality::ProbablePrime`] instead.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let none = Limits::none();
/// assert!(sorrel_prime::is_prime(&(Integer::from(10).power(30) + 57), &none).unwrap());
/// assert!(!sorrel_prime::is_prime(&(Integer::from(10).power(30) + 59), &none).unwrap());
/// ```
pub fn is_prime(n: &Integer, limits: &Limits) -> Result<bool> {
    match primality(n, limits)? {
        Primality::Composite => Ok(false),
        Primality::Prime => Ok(true),
        Primality::ProbablePrime => prove(n, limits),
    }
}

/// The smallest prime above `n`, proven.
///
/// A candidate that can neither be proven nor refuted is refused by name; `next_probable_prime`
/// gives it without a proof.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let n = Integer::from(10).power(30);
/// assert_eq!(sorrel_prime::next_prime(&n, &Limits::none()), Ok(n + 57));
/// ```
pub fn next_prime(n: &Integer, limits: &Limits) -> Result<Integer> {
    let mut from = n.clone();
    loop {
        // A composite number here would be one that the test of Baillie, Pomerance, Selfridge and
        // Wagstaff takes for a prime. None is known, and the next candidate would be the answer.
        let candidate = crate::next_probable_prime(&from, limits)?;
        if is_prime(&candidate, limits)? {
            return Ok(candidate);
        }
        from = candidate;
    }
}

/// The largest prime below `n`, proven, or nothing when there is none, which is below 3.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let n = Integer::from(10).power(30);
/// assert_eq!(sorrel_prime::previous_prime(&n, &Limits::none()), Ok(Some(n - 11)));
/// ```
pub fn previous_prime(n: &Integer, limits: &Limits) -> Result<Option<Integer>> {
    let mut from = n.clone();
    loop {
        let Some(candidate) = crate::previous_probable_prime(&from, limits)? else {
            return Ok(None);
        };
        if is_prime(&candidate, limits)? {
            return Ok(Some(candidate));
        }
        from = candidate;
    }
}

/// Proves a probable prime with the factors of n - 1, or refuses by name.
fn prove(n: &Integer, limits: &Limits) -> Result<bool> {
    if n.bits() > PROVABLE_BITS {
        return Err(unproven(n));
    }
    let less = n - 1;
    for (q, _) in crate::factor::split(&less, limits)? {
        if !is_prime(&q, limits)? || !has_witness(n, &less, &q, limits)? {
            return Err(unproven(n));
        }
    }
    Ok(true)
}

/// Whether some base shows that no prime factor of n is one more than a multiple of q.
fn has_witness(n: &Integer, less: &Integer, q: &Integer, limits: &Limits) -> Result<bool> {
    let exponent = less.exact_quotient(q);
    for base in 2..BASES {
        let power = Integer::from(base).power_mod(&exponent, n, limits)?;
        let is_coprime = (&power - 1).gcd_within(n, limits)?.is_one();
        if is_coprime && power.power_mod(q, n, limits)?.is_one() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The refusal for a number that is probably prime but was not proven.
fn unproven(n: &Integer) -> Error {
    Error::unsupported(format!("a proof that {n} is prime"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_primes_above_the_thirteen_bases() {
        let none = Limits::none();
        // Above 3317044064679887385961981, where the bases stop proving.
        for n in [Integer::from(10).power(25) + 13, Integer::from(2).power(89) - 1] {
            assert!(is_prime(&n, &none).unwrap(), "{n}");
            assert!(!is_prime(&(&n + 2), &none).unwrap(), "{n} + 2");
        }
    }

    #[test]
    fn proven_primes_next_to_a_number() {
        let none = Limits::none();
        // Above the bases, so that the factors of n - 1 have to prove the answers.
        let n = Integer::from(10).power(25);
        let next = next_prime(&n, &none).unwrap();
        let previous = previous_prime(&n, &none).unwrap().unwrap();
        // Every number in between is composite, and the answers themselves are prime.
        for (p, step) in [(next, 1), (previous, -1)] {
            let mut between = (1..).map(|k| &n + k * step).take_while(|m| m != &p);
            assert!(between.all(|m| primality(&m, &none) == Ok(Primality::Composite)), "{p}");
            assert!(is_prime(&p, &none).unwrap(), "{p}");
        }
        assert_eq!(previous_prime(&Integer::from(2), &none), Ok(None));
    }

    #[test]
    fn refuses_a_proof_that_is_too_long() {
        let none = Limits::none();
        let n = Integer::from(2).power(521) - 1;
        let refusal = is_prime(&n, &none).unwrap_err();
        assert!(refusal.to_string().contains("a proof that 686479766013"), "{refusal}");
        assert_eq!(primality(&n, &none).unwrap(), Primality::ProbablePrime);
    }
}
