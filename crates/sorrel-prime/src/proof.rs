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
//! below the square root, the factors of n + 1 are tried in the same way with sequences of Lucas
//! (Morrison, "A note on primality testing using Lucas sequences", Mathematics of Computation 29,
//! 1975). When neither is enough, or the number is above [`PROVABLE_BITS`], a proof is refused by
//! name.

use crate::factor::{split, split_partly};
use crate::primality::{Primality, primality};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;

/// Up to how many bits n - 1 is factored completely, which gives a proof unless all the bases of
/// one of its primes fail. It covers the primes of products of two primes of 60 digits. Proofs of
/// 12 random primes of 164 to 166 bits took 6 to 141 ms here. Factoring n - 1 for 16 random primes
/// took up to 2.2 s at 200 bits, and at 232 bits up to half a minute, while one of them was not
/// done after 40 s. That is too long for a test.
const COMPLETE_BITS: usize = 168;

/// Up to how many bits a proof is tried at all, with the cheap factors of n - 1 and n + 1.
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

/// Proves a probable prime with the factors of n - 1 or of n + 1, or refuses by name.
fn prove(n: &Integer, limits: &Limits) -> Result<bool> {
    if n.bits() > PROVABLE_BITS {
        return Err(unproven(n));
    }
    match proves_by_less_one(n, limits)? || proves_by_plus_one(n, limits)? {
        true => Ok(true),
        false => Err(unproven(n)),
    }
}

/// Whether the known part of n - 1 proves n prime.
fn proves_by_less_one(n: &Integer, limits: &Limits) -> Result<bool> {
    let less = n - 1;
    let mut known = Integer::ONE;
    for (q, exponent) in proven_factors(&less, n, limits)? {
        if has_witness(n, &less, &q, limits)? {
            known *= q.power(exponent);
        }
    }
    // Every prime factor of n is one more than a multiple of the known part, so above the square
    // root there is only one, n itself.
    Ok(&known * &known > *n)
}

/// Whether the known part of n + 1 proves n prime, with a sequence of Lucas whose Q and
/// D = P^2 - 4Q are no squares modulo n, for P from 1 on.
///
/// If n divides U_(n+1), and U_((n+1)/q) is coprime to n for every prime q of the known part, then
/// every prime factor of n is one more or one less than a multiple of the known part. So n is prime
/// when the known part is above sqrt(n) + 1. A Q that is a square would never do for q = 2, as
/// U_((n+1)/2) is then a multiple of every prime n (Lehmer, 1930).
fn proves_by_plus_one(n: &Integer, limits: &Limits) -> Result<bool> {
    let Some(q) = non_residue(n)? else { return Ok(false) };
    let primes = proven_factors(&(n + 1), n, limits)?;
    for p in 1..BASES as i64 {
        let known = known_by_lucas(n, (p, q), &primes, limits)?;
        if known.is_some_and(|known| (&known - 1) * (&known - 1) > *n) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The first of 2, -2, 3, -3 and so on that is no square modulo n.
fn non_residue(n: &Integer) -> Result<Option<i64>> {
    for q in (2..BASES as i64).flat_map(|q| [q, -q]) {
        if Integer::from(q).div_rem(n)?.1.jacobi(n)? == -1 {
            return Ok(Some(q));
        }
    }
    Ok(None)
}

/// The part of n + 1 whose primes the sequence with P and Q vouches for, or nothing when D is a
/// square modulo n, or n doesn't divide U_(n+1).
fn known_by_lucas(
    n: &Integer,
    (p, q): (i64, i64),
    primes: &[(Integer, u64)],
    limits: &Limits,
) -> Result<Option<Integer>> {
    if Integer::from(p * p - 4 * q).div_rem(n)?.1.jacobi(n)? != -1 {
        return Ok(None);
    }
    let (pq, more) = ((Integer::from(p), Integer::from(q)), n + 1);
    if !scaled_u((&pq.0, &pq.1), &more, n, limits)?.is_zero() {
        return Ok(None);
    }
    let mut known = Integer::ONE;
    for (prime, exponent) in primes {
        let scaled = scaled_u((&pq.0, &pq.1), &more.exact_quotient(prime), n, limits)?;
        if scaled.gcd_within(n, limits)?.is_one() {
            known *= prime.power(*exponent);
        }
    }
    Ok(Some(known))
}

/// D U_k modulo n, which is 2 V_(k+1) - P V_k. D is coprime to n, so this is zero or coprime to n
/// exactly when U_k is.
fn scaled_u(
    (p, q): (&Integer, &Integer),
    k: &Integer,
    n: &Integer,
    limits: &Limits,
) -> Result<Integer> {
    let reduce = |x: Integer| -> Result<Integer> { Ok(x.div_rem(n)?.1) };
    // V_j, V_(j+1) and Q^j, from V_0 = 2, V_1 = P and Q^0 = 1.
    let (mut v, mut next, mut power) = (Integer::from(2), reduce(p.clone())?, Integer::ONE);
    for place in (0..k.bits()).rev() {
        if place % 64 == 0 {
            limits.check()?;
        }
        // V_(2j+1) = V_j V_(j+1) - P Q^j.
        let cross = reduce(&v * &next - p * &power)?;
        if k.bit(place) {
            // V_(2j+2) = V_(j+1)^2 - 2 Q^(j+1), and Q^(2j+1) = Q^j Q^(j+1).
            let up = reduce(&power * q)?;
            (v, next) = (cross, reduce(&next * &next - &up * 2)?);
            power = reduce(&power * &up)?;
        } else {
            // V_2j = V_j^2 - 2 Q^j, and Q^2j.
            (v, next) = (reduce(&v * &v - &power * 2)?, cross);
            power = reduce(&power * &power)?;
        }
    }
    reduce(next * 2 - p * v)
}

/// The prime factors of a neighbour of n that are proven, with their exponents: all of them up to
/// [`COMPLETE_BITS`], and the cheap ones above.
fn proven_factors(m: &Integer, n: &Integer, limits: &Limits) -> Result<Vec<(Integer, u64)>> {
    let factors = match n.bits() <= COMPLETE_BITS {
        true => split(m, limits)?,
        false => split_partly(m, limits)?,
    };
    let mut proven = Vec::new();
    for (q, exponent) in factors {
        if is_proven_prime(&q, limits)? {
            proven.push((q, exponent));
        }
    }
    Ok(proven)
}

/// Whether a factor of a neighbour of n is proven prime. A composite one, and one whose proof is
/// out of reach, are no part of the known part.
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

    /// Composite numbers with a sequence of Lucas where n divides U_(n+1), so that only the
    /// greatest common divisors keep them from being proven.
    #[test]
    fn composite_numbers_are_never_proven_by_n_plus_one() {
        let none = Limits::none();
        for n in [15, 21, 33, 35, 39, 51, 55, 63, 65, 75, 87, 91] {
            assert!(!proves_by_plus_one(&Integer::from(n), &none).unwrap(), "{n}");
        }
    }

    /// The values of D U_k against the sequence itself: U_0 = 0, U_1 = 1, and
    /// U_(k+1) = P U_k - Q U_(k-1).
    #[test]
    fn lucas_sequences_against_their_recurrence() {
        for (p, q) in [(3i64, 2i64), (1, -3), (5, 7), (4, 1)] {
            check_sequence(p, q);
        }
    }

    fn check_sequence(p: i64, q: i64) {
        let (none, n) = (Limits::none(), Integer::from(1_000_003));
        let pq = (Integer::from(p), Integer::from(q));
        let (mut before, mut u) = (Integer::ZERO, Integer::ONE);
        for k in 1..200i64 {
            let wanted = (&u * (p * p - 4 * q)).div_rem(&n).unwrap().1;
            let found = scaled_u((&pq.0, &pq.1), &Integer::from(k), &n, &none).unwrap();
            assert_eq!(found, wanted, "P = {p}, Q = {q}, k = {k}");
            (before, u) = (u.clone(), (&u * p - before * q).div_rem(&n).unwrap().1);
        }
    }

    /// Primes whose n + 1 has only small factors: 3 * 2^206 - 1 and 2^607 - 1.
    #[test]
    fn proves_primes_with_part_of_n_plus_one() {
        let none = Limits::none();
        let two = Integer::from(2);
        for n in [two.power(206) * 3 - 1, two.power(607) - 1] {
            assert!(!proves_by_less_one(&n, &none).unwrap(), "{n}");
            assert!(is_prime(&n, &none).unwrap(), "{n}");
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
