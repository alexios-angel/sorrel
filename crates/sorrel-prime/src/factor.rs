//! Factoring an integer into primes.
//!
//! Small primes are divided out, and what is left is split again and again: a probable prime is a
//! leaf, a perfect power is replaced by its base, and everything else goes to the elliptic curves
//! for a small factor and then to the quadratic sieve.

use crate::ecm::{LEVELS, find_small_factor};
use crate::powers::perfect_power;
use crate::primality::{Primality, probable_primality};
use crate::proof::is_prime;
use crate::sieve::Primes;
use crate::siqs::find_factor;
use crate::word::{DIVISORS, factor_word};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;
use sorrel_word::Modulus;

/// The primes of a number with their exponents, ascending, every one of them proven prime.
///
/// A negative number is factored by its size, and 1 and -1 have no factors. Zero is refused, and so
/// is a factor whose primality cannot be proven; `factor_probable` gives those as probable primes.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let factors = sorrel_prime::factor(&Integer::from(5040), &Limits::none()).unwrap();
/// let primes: Vec<(i64, u64)> = factors.iter().map(|(p, e)| (p.to_i64().unwrap(), *e)).collect();
/// assert_eq!(primes, [(2, 4), (3, 2), (5, 1), (7, 1)]);
/// ```
pub fn factor(n: &Integer, limits: &Limits) -> Result<Vec<(Integer, u64)>> {
    let mut factors = Vec::new();
    for (prime, exponent) in split(n, limits)? {
        if !is_prime(&prime, limits)? {
            return Err(Error::invalid(format!("{prime} divides {n} but is not prime")));
        }
        factors.push((prime, exponent));
    }
    Ok(factors)
}

/// The factors of a number, where each one says whether it is proven prime or only probably prime.
///
/// No proof above 2^64 is attempted beyond the cheap ones, so this never refuses a factor.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_prime::Primality;
/// let n = Integer::from(1u64 << 62) * 15;
/// let factors = sorrel_prime::factor_probable(&n, &Limits::none()).unwrap();
/// assert_eq!(factors[0], (Integer::from(2), 62, Primality::Prime));
/// ```
pub fn factor_probable(n: &Integer, limits: &Limits) -> Result<Vec<(Integer, u64, Primality)>> {
    let mut factors = Vec::new();
    for (prime, exponent) in split(n, limits)? {
        let how = crate::primality(&prime, limits)?;
        factors.push((prime, exponent, how));
    }
    Ok(factors)
}

/// The primes of a number up to a limit, with whatever is left over at the end.
///
/// Only the primes up to `limit` are divided out, so the last factor can be composite. A leftover
/// that is a perfect power is split into its base, because that costs almost nothing.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let n = Integer::from(10_000_000_001u64);
/// let found = sorrel_prime::factor_to_limit(&n, 200, &Limits::none()).unwrap();
/// let parts: Vec<(i64, u64)> = found.iter().map(|(p, e)| (p.to_i64().unwrap(), *e)).collect();
/// assert_eq!(parts, [(101, 1), (99_009_901, 1)]);
/// ```
pub fn factor_to_limit(n: &Integer, limit: u64, limits: &Limits) -> Result<Vec<(Integer, u64)>> {
    if n.is_zero() {
        return Err(Error::invalid("the factors of zero"));
    }
    let mut found = Vec::new();
    let mut rest = n.abs();
    for prime in Primes::new(2, limit.saturating_add(1), limits) {
        let prime = prime?;
        let exponent = remove(&mut rest, prime)?;
        if exponent > 0 {
            found.push((Integer::from(prime), exponent));
        }
        if rest.is_one() {
            break;
        }
    }
    let mut work = vec![(rest, 1)];
    while let Some((number, multiplicity)) = work.pop() {
        limits.check()?;
        keep_leftover(number, multiplicity, &mut found, &mut work, limits)?;
    }
    merge(&mut found);
    Ok(found)
}

/// What is left when the small primes are out: a perfect power becomes its base, and everything
/// else is a factor as it is, prime or not.
fn keep_leftover(
    number: Integer,
    multiplicity: u64,
    found: &mut Vec<(Integer, u64)>,
    work: &mut Vec<(Integer, u64)>,
    limits: &Limits,
) -> Result<()> {
    if number.is_one() {
        return Ok(());
    }
    match perfect_power(&number, limits)? {
        Some((base, degree)) => work.push((base, multiplicity * degree)),
        None => found.push((number, multiplicity)),
    }
    Ok(())
}

/// How a number without small factors that is neither a probable prime nor a perfect power is
/// split: a factor of it, or nothing to keep it as it is.
type Finder = fn(&Integer, &Limits) -> Result<Option<Integer>>;

/// The probable primes of a number with their exponents, ascending.
pub(crate) fn split(n: &Integer, limits: &Limits) -> Result<Vec<(Integer, u64)>> {
    split_with(n, |number, limits| large_factor(number, limits).map(Some), limits)
}

/// The factors of a number that are found cheaply, ascending: the primes below 2048, perfect
/// powers, and what the first level of the curves splits off. A factor can be composite.
pub(crate) fn split_partly(n: &Integer, limits: &Limits) -> Result<Vec<(Integer, u64)>> {
    split_with(n, |number, limits| find_small_factor(number, &LEVELS[..1], limits), limits)
}

/// The factors of a number, where `finder` splits what is left at the end.
fn split_with(n: &Integer, finder: Finder, limits: &Limits) -> Result<Vec<(Integer, u64)>> {
    if n.is_zero() {
        return Err(Error::invalid("the factors of zero"));
    }
    let mut found = Vec::new();
    let mut rest = n.abs();
    divide_small(&mut rest, &mut found)?;
    let mut work = vec![(rest, 1)];
    while let Some((number, multiplicity)) = work.pop() {
        limits.check()?;
        split_one((number, multiplicity), &mut found, &mut work, finder, limits)?;
    }
    merge(&mut found);
    Ok(found)
}

/// Sorts the factors and adds up the exponents of those that are equal.
fn merge(found: &mut Vec<(Integer, u64)>) {
    found.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    found.dedup_by(|later, kept| {
        later.0 == kept.0 && {
            kept.1 += later.1;
            true
        }
    });
}

/// Divides out the primes below 2048, which is cheap for a number of any size. The primes between
/// that and the largest of the sieve's base are found when the base is built.
fn divide_small(rest: &mut Integer, found: &mut Vec<(Integer, u64)>) -> Result<()> {
    let twos = rest.trailing_zeros() as u64;
    if twos > 0 {
        found.push((Integer::from(2), twos));
        *rest = &*rest >> twos as usize;
    }
    for &(p, _, _) in &DIVISORS {
        let exponent = remove(rest, p)?;
        if exponent > 0 {
            found.push((Integer::from(p), exponent));
        }
    }
    Ok(())
}

/// Splits one number: a leaf goes to the factors, and a composite gives two smaller numbers, or is
/// a leaf when the finder has no factor of it.
fn split_one(
    (number, multiplicity): (Integer, u64),
    found: &mut Vec<(Integer, u64)>,
    work: &mut Vec<(Integer, u64)>,
    finder: Finder,
    limits: &Limits,
) -> Result<()> {
    if number.is_one() {
        return Ok(());
    }
    if let Some(word) = number.to_u64() {
        let parts = factor_word(word)?;
        found.extend(parts.iter().map(|&(p, e)| (Integer::from(p), u64::from(e) * multiplicity)));
        return Ok(());
    }
    if probable_primality(&number, limits)? != Primality::Composite {
        found.push((number, multiplicity));
        return Ok(());
    }
    if let Some((base, degree)) = perfect_power(&number, limits)? {
        work.push((base, multiplicity * degree));
        return Ok(());
    }
    match finder(&number, limits)? {
        Some(factor) => {
            work.push((number.exact_quotient(&factor), multiplicity));
            work.push((factor, multiplicity));
        }
        None => found.push((number, multiplicity)),
    }
    Ok(())
}

/// A factor of a composite number without small factors that is no perfect power.
///
/// The curves look for a small factor first. In a product of two primes of the same size they find
/// nothing, so they get more levels only for larger numbers, where the sieve takes much longer.
/// The sieve finds a factor of any size, up to its limit of 300 bits. Above that only the curves
/// are left, with all their levels, and when they find nothing the sieve refuses the number by its
/// size.
fn large_factor(number: &Integer, limits: &Limits) -> Result<Integer> {
    let levels = match number.bits() {
        0..130 => 0,
        130..180 => 1,
        180..240 => 2,
        240..=300 => 3,
        _ => LEVELS.len(),
    };
    match find_small_factor(number, &LEVELS[..levels], limits)? {
        Some(factor) => Ok(factor),
        None => find_factor(number, limits),
    }
}

/// Divides out every power of a prime, and gives how often it divided.
pub(crate) fn remove(value: &mut Integer, p: u64) -> Result<u64> {
    let modulus = Modulus::new(p)?;
    let divisor = Integer::from(p);
    let mut exponent = 0;
    while value.modulo_word(&modulus) == 0 {
        *value = value.exact_quotient(&divisor);
        exponent += 1;
    }
    Ok(exponent)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Random;

    /// Multiplying the factors gives the number back, and every factor is prime.
    fn check(n: &Integer) -> Vec<(Integer, u64)> {
        let none = Limits::none();
        let factors = factor(n, &none).unwrap();
        let mut product = Integer::ONE;
        for (prime, exponent) in &factors {
            assert!(crate::primality(prime, &none).unwrap() == Primality::Prime, "{prime}");
            product *= prime.power(*exponent);
        }
        assert_eq!(product, n.abs(), "{n}");
        assert!(factors.windows(2).all(|pair| pair[0].0 < pair[1].0), "{n}");
        factors
    }

    #[test]
    fn small_numbers() {
        for n in 1i64..200 {
            assert_eq!(check(&Integer::from(n)).len(), count_of_primes(n));
            check(&Integer::from(-n));
        }
    }

    /// The number of different primes, found by dividing.
    fn count_of_primes(n: i64) -> usize {
        (2..=n).filter(|&p| n % p == 0 && is_small_prime(p)).count()
    }

    fn is_small_prime(p: i64) -> bool {
        (2..p).all(|divisor| p % divisor != 0)
    }

    #[test]
    fn products_of_two_primes() {
        let none = Limits::none();
        let mut random = Random::new(5);
        for _ in 0..3 {
            let primes = [random.word() | 1 << 40, random.word() | 1 << 41];
            let parts: Vec<Integer> = primes
                .iter()
                .map(|&p| crate::next_prime_word(p).unwrap_or(2))
                .map(Integer::from)
                .collect();
            let n = &parts[0] * &parts[1];
            assert_eq!(check(&n).len(), 2, "{n}");
            assert!(crate::proof::is_prime(&n, &none).is_ok_and(|is| !is));
        }
    }

    #[test]
    fn powers_and_edges() {
        let big = Integer::from(1_000_003u64).power(5) * Integer::from(7);
        assert_eq!(check(&big), [(Integer::from(7), 1), (Integer::from(1_000_003), 5)]);
        assert!(factor(&Integer::ZERO, &Limits::none()).is_err());
        assert!(check(&Integer::ONE).is_empty());
        assert!(check(&Integer::from(-1)).is_empty());
    }

    /// A number above the size of the sieve, whose small factors the curves find.
    #[test]
    fn small_factors_of_large_numbers() {
        let none = Limits::none();
        let mersenne = Integer::from(2).power(127) - 1;
        let small = [Integer::from(10_000_000_019u64), Integer::from(1_000_000_000_039u64)];
        let n = &small[0] * &small[1] * mersenne.power(2) * &mersenne;
        let found = factor_probable(&n, &none).unwrap();
        let primes: Vec<(Integer, u64)> = found.iter().map(|(p, e, _)| (p.clone(), *e)).collect();
        assert_eq!(primes, [(small[0].clone(), 1), (small[1].clone(), 1), (mersenne.clone(), 3)]);
    }

    #[test]
    fn factors_up_to_a_limit() {
        let none = Limits::none();
        let value = |n: &Integer| n.to_i64().unwrap();
        // The last factor is left as it is, composite or not, and 101 comes out as a power.
        let left = factor_to_limit(&Integer::from(10_000_000_001u64), 200, &none).unwrap();
        assert_eq!(
            left.iter().map(|(p, e)| (value(p), *e)).collect::<Vec<_>>(),
            [(101, 1), (99_009_901, 1)]
        );
        let power = Integer::from(101).power(7) * 3;
        let parts = factor_to_limit(&power, 5, &none).unwrap();
        assert_eq!(
            parts.iter().map(|(p, e)| (value(p), *e)).collect::<Vec<_>>(),
            [(3, 1), (101, 7)]
        );
        // Below the limit everything is prime, as in a full factorization.
        for n in 1i64..200 {
            let found = factor_to_limit(&Integer::from(n), 200, &none).unwrap();
            assert_eq!(found, factor(&Integer::from(n), &none).unwrap(), "{n}");
        }
        assert!(factor_to_limit(&Integer::ZERO, 10, &none).is_err());
    }
}
