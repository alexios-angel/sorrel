//! Proofs that a number above 2^64 is prime.
//!
//! The first 13 primes as bases of the strong test prove everything below
//! 3317044064679887385961981. Above that the factors of n - 1 do it: take a divisor of n - 1 that is
//! factored completely, and call it the known part. If every prime q of the known part has a base a
//! with a^(n-1) = 1 and gcd(a^((n-1)/q) - 1, n) = 1 modulo n, then every prime factor of n is one
//! more than a multiple of the known part, so n is prime as soon as that part is above its square
//! root (Brillhart, Lehmer and Selfridge, "New primality criteria and factorizations of 2^m +- 1",
//! Mathematics of Computation 29, 1975, after Pocklington, 1914).
//!
//! Up to [`COMPLETE_BITS`], n - 1 is factored completely, so the known part is all of it. Above
//! that only the factors that are found cheaply count: the primes below 2048 and what the first
//! level of the elliptic curves splits off. Each factor is proven prime itself, which ends because
//! they are smaller, and one whose proof is out of reach doesn't count. When the known part stays
//! below the square root, or the number is above [`PROVABLE_BITS`], a proof is refused by name.

use crate::factor::{split, split_partly};
use crate::primality::{Primality, primality};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;

/// Up to how many bits n - 1 is factored completely, which gives a proof unless all the bases of
/// one of its primes fail. Factoring a number of this size takes a few hundred milliseconds here,
/// and it covers products of two primes of 60 digits.
const COMPLETE_BITS: usize = 168;

/// Up to how many bits a proof is tried at all, with the cheap factors of n - 1.
pub(crate) const PROVABLE_BITS: usize = 1024;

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
    let factors = match n.bits() <= COMPLETE_BITS {
        true => split(&less, limits)?,
        false => split_partly(&less, limits)?,
    };
    let mut known = Integer::ONE;
    for (q, exponent) in factors {
        if is_proven_prime(&q, limits)? && has_witness(n, &less, &q, limits)? {
            known *= q.power(exponent);
        }
    }
    // Every prime factor of n is one more than a multiple of the known part, so above the square
    // root there is only one, n itself.
    match &known * &known > *n {
        true => Ok(true),
        false => Err(unproven(n)),
    }
}

/// Whether a factor of n - 1 is proven prime. A composite one, and one whose proof is out of
/// reach, are no part of the known part.
fn is_proven_prime(q: &Integer, limits: &Limits) -> Result<bool> {
    match is_prime(q, limits) {
        Err(Error::Unsupported(_)) => Ok(false),
        other => other,
    }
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
pub(crate) mod tests {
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

    /// A prime p of 343 bits, where p - 1 is twice two primes of 171 and 172 bits.
    pub(crate) fn out_of_reach() -> Integer {
        let two = Integer::from(2);
        (two.power(170) + 49) * (two.power(171) + 46229) * 2 + 1
    }

    #[test]
    fn refuses_a_proof_that_is_out_of_reach() {
        let none = Limits::none();
        let n = out_of_reach();
        let refusal = is_prime(&n, &none).unwrap_err();
        assert!(refusal.to_string().contains("a proof that 895897896871"), "{refusal}");
        assert_eq!(primality(&n, &none).unwrap(), Primality::ProbablePrime);
        let above = Integer::from(2).power(1279) - 1;
        assert!(is_prime(&above, &none).unwrap_err().to_string().contains("a proof that"));
    }

    /// Composite numbers whose n - 1 has primes with witnesses: 561 passes Fermat's test to every
    /// base coprime to it, and the known parts of 1387, 2047 and 3277 are above their cube roots.
    #[test]
    fn composite_numbers_are_never_proven() {
        let none = Limits::none();
        for n in [561, 1387, 2047, 3277] {
            assert!(prove(&Integer::from(n), &none).is_err(), "{n}");
        }
    }

    /// Primes above the complete factorization of n - 1, whose cheap factors are enough.
    #[test]
    fn proves_primes_with_part_of_n_less_one() {
        let none = Limits::none();
        // 3 * 2^189 + 1 is a prime of Proth's form, and 2^521 - 2 has many small factors.
        let two = Integer::from(2);
        for n in [two.power(189) * 3 + 1, two.power(521) - 1] {
            assert!(is_prime(&n, &none).unwrap(), "{n}");
        }
    }
}
