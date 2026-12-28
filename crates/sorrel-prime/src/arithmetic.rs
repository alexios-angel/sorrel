//! The classical functions of a number: how many numbers are coprime to it, how many divisors it
//! has, and what they add up to.

use crate::factor::factor;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;

/// How many numbers from 1 to n are coprime to n, which is Euler's totient.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let phi = sorrel_prime::totient(&Integer::from(36), &Limits::none()).unwrap();
/// assert_eq!(phi, Integer::from(12));
/// ```
pub fn totient(n: &Integer, limits: &Limits) -> Result<Integer> {
    let mut value = Integer::ONE;
    for (prime, exponent) in factors_of(n, "the totient", limits)? {
        value = value * (&prime - 1) * prime.power(exponent - 1);
    }
    Ok(value)
}

/// The smallest exponent that takes every number coprime to n to 1, which is Carmichael's function.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let lambda = sorrel_prime::reduced_totient(&Integer::from(36), &Limits::none()).unwrap();
/// assert_eq!(lambda, Integer::from(6));
/// ```
pub fn reduced_totient(n: &Integer, limits: &Limits) -> Result<Integer> {
    let mut value = Integer::ONE;
    for (prime, exponent) in factors_of(n, "Carmichael's function", limits)? {
        // The numbers coprime to 2^e are cyclic only up to e = 2; above it they need one power less.
        let less = u64::from(prime == Integer::from(2) && exponent > 2);
        let part = (&prime - 1) * prime.power(exponent - 1 - less);
        value = value.lcm(&part);
    }
    Ok(value)
}

/// Zero if a square divides n, and otherwise 1 or -1 as n has an even or odd number of primes.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let none = Limits::none();
/// assert_eq!(sorrel_prime::moebius(&Integer::from(30), &none).unwrap(), -1);
/// assert_eq!(sorrel_prime::moebius(&Integer::from(12), &none).unwrap(), 0);
/// ```
pub fn moebius(n: &Integer, limits: &Limits) -> Result<i32> {
    let factors = factors_of(n, "Moebius' function", limits)?;
    if factors.iter().any(|&(_, exponent)| exponent > 1) {
        return Ok(0);
    }
    Ok(if factors.len() % 2 == 0 { 1 } else { -1 })
}

/// How many divisors n has, with 1 and n among them.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let count = sorrel_prime::divisor_count(&Integer::from(36), &Limits::none()).unwrap();
/// assert_eq!(count, Integer::from(9));
/// ```
pub fn divisor_count(n: &Integer, limits: &Limits) -> Result<Integer> {
    divisor_sigma(n, 0, limits)
}

/// The sum of the powers of the divisors of n, so the number of them for a power of zero.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let sum = sorrel_prime::divisor_sigma(&Integer::from(6), 1, &Limits::none()).unwrap();
/// assert_eq!(sum, Integer::from(12));
/// ```
pub fn divisor_sigma(n: &Integer, power: u64, limits: &Limits) -> Result<Integer> {
    let mut value = Integer::ONE;
    for (prime, exponent) in factors_of(n, "the sum of the divisors", limits)? {
        value *= part_of_sigma(&prime, exponent, power, limits)?;
    }
    Ok(value)
}

/// What one prime power adds to the sum of the powers of the divisors.
fn part_of_sigma(prime: &Integer, exponent: u64, power: u64, limits: &Limits) -> Result<Integer> {
    if power == 0 {
        return Ok(Integer::from(exponent + 1));
    }
    let step = prime.power_within(power, limits)?;
    let whole = step.power_within(exponent + 1, limits)? - 1;
    Ok(whole.exact_quotient(&(&step - 1)))
}

/// All the divisors of a number, ascending. A negative number has the divisors of its size.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let divisors = sorrel_prime::divisors(&Integer::from(28), &Limits::none()).unwrap();
/// let values: Vec<i64> = divisors.iter().map(|d| d.to_i64().unwrap()).collect();
/// assert_eq!(values, [1, 2, 4, 7, 14, 28]);
/// ```
pub fn divisors(n: &Integer, limits: &Limits) -> Result<Vec<Integer>> {
    let mut found = unsorted_divisors(n, limits)?;
    found.sort_unstable();
    Ok(found)
}

/// The same in the order in which they are built: first the powers of the smallest prime, then
/// those times each power of the next prime, and so on. The last one is the number itself.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let divisors = sorrel_prime::unsorted_divisors(&Integer::from(24), &Limits::none()).unwrap();
/// let values: Vec<i64> = divisors.iter().map(|d| d.to_i64().unwrap()).collect();
/// assert_eq!(values, [1, 2, 4, 8, 3, 6, 12, 24]);
/// ```
pub fn unsorted_divisors(n: &Integer, limits: &Limits) -> Result<Vec<Integer>> {
    if n.is_zero() {
        return Ok(Vec::new());
    }
    let factors = factors_of(&n.abs(), "the divisors", limits)?;
    let count = factors.iter().fold(1, |count: u64, &(_, e)| count.saturating_mul(e + 1));
    let bytes = usize::try_from(count).unwrap_or(usize::MAX).saturating_mul(32 + n.bits() / 8);
    let _room = limits.room(bytes)?;
    let mut found = vec![Integer::ONE];
    for (prime, exponent) in factors {
        let so_far = found.clone();
        let mut power = Integer::ONE;
        for _ in 0..exponent {
            limits.check()?;
            power *= &prime;
            found.extend(so_far.iter().map(|divisor| divisor * &power));
        }
    }
    Ok(found)
}

/// The product of the first n primes, or of the primes up to n.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let first = sorrel_prime::primorial(4, true, &Limits::none()).unwrap();
/// assert_eq!(first, Integer::from(210));
/// ```
pub fn primorial(n: u64, is_count: bool, limits: &Limits) -> Result<Integer> {
    if is_count && n == 0 {
        return Err(Error::invalid("the product of no primes"));
    }
    let bound = if is_count { crate::nth_prime(n, limits)? + 1 } else { n.saturating_add(1) };
    // The product has about 1.45 bits for each number up to the bound.
    let _room = limits.room(usize::try_from(bound).unwrap_or(usize::MAX))?;
    let (mut parts, mut word) = (Vec::new(), 1u64);
    for prime in crate::Primes::new(0, bound, limits) {
        let prime = prime?;
        word = word.checked_mul(prime).unwrap_or_else(|| {
            parts.push(Integer::from(word));
            prime
        });
    }
    parts.push(Integer::from(word));
    product_of(parts, limits)
}

/// The product of many numbers, two neighbours at a time, so that the long products are few.
fn product_of(mut parts: Vec<Integer>, limits: &Limits) -> Result<Integer> {
    while parts.len() > 1 {
        let pairs = parts.chunks(2).map(|pair| match pair {
            [a, b] => a.multiply(b, limits),
            _ => Ok(pair[0].clone()),
        });
        parts = pairs.collect::<Result<_>>()?;
    }
    Ok(parts.pop().unwrap_or(Integer::ONE))
}

/// How many ways n can be written as a sum of positive numbers, where the order does not count.
///
/// This is Euler's recurrence over the pentagonal numbers (Euler, "Introductio in analysin
/// infinitorum", 1748), which needs the values for every smaller number.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// assert_eq!(sorrel_prime::partitions(25, &Limits::none()).unwrap(), Integer::from(1958));
/// ```
pub fn partitions(n: u64, limits: &Limits) -> Result<Integer> {
    let size = usize::try_from(n).map_err(|_| Error::unsupported("so many partitions"))?;
    // The number for n has fewer than 3.71 sqrt(n) bits (Hardy and Ramanujan, 1918), which is less
    // than half a byte for each unit of the root.
    let _room = limits.room(size.saturating_add(1).saturating_mul(33 + size.isqrt() / 2))?;
    let mut counts = vec![Integer::ZERO; size + 1];
    counts[0] = Integer::ONE;
    for upto in 1..=size {
        limits.check()?;
        counts[upto] = pentagonal_sum(&counts, upto);
    }
    Ok(counts.swap_remove(size))
}

/// One step of Euler's recurrence: the signed sum over the pentagonal numbers below it.
fn pentagonal_sum(counts: &[Integer], upto: usize) -> Integer {
    let mut sum = Integer::ZERO;
    for step in 1.. {
        let (first, second) = (step * (3 * step - 1) / 2, step * (3 * step + 1) / 2);
        if first > upto {
            return sum;
        }
        let pair =
            &counts[upto - first] + counts.get(upto.wrapping_sub(second)).unwrap_or(&Integer::ZERO);
        sum = if step % 2 == 1 { sum + pair } else { sum - pair };
    }
    sum
}

/// The factors of a number that has to be positive.
fn factors_of(n: &Integer, what: &str, limits: &Limits) -> Result<Vec<(Integer, u64)>> {
    if n.is_zero() || n.is_negative() {
        return Err(Error::invalid(format!("{what} of a number that is not positive")));
    }
    factor(n, limits)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Stop;

    /// The slow definitions, for every small number.
    #[test]
    fn small_numbers_against_the_definitions() {
        let none = Limits::none();
        for n in 1i64..200 {
            let number = Integer::from(n);
            let coprime = (1..=n).filter(|&a| gcd(a, n) == 1).count();
            assert_eq!(totient(&number, &none).unwrap(), Integer::from(coprime as i64), "{n}");
            let all: Vec<Integer> = (1..=n).filter(|&d| n % d == 0).map(Integer::from).collect();
            assert_eq!(divisors(&number, &none).unwrap(), all, "{n}");
            assert_eq!(divisor_count(&number, &none).unwrap(), Integer::from(all.len() as i64));
            let sum: Integer = all.iter().map(|d| d * d).sum();
            assert_eq!(divisor_sigma(&number, 2, &none).unwrap(), sum, "{n}");
        }
    }

    fn gcd(a: i64, b: i64) -> i64 {
        if b == 0 { a } else { gcd(b, a % b) }
    }

    #[test]
    fn carmichael_and_moebius() {
        let none = Limits::none();
        for n in 1i64..100 {
            let lambda = reduced_totient(&Integer::from(n), &none).unwrap();
            let power = lambda.to_u64().unwrap();
            let coprime = (1..n).filter(|&a| gcd(a, n) == 1);
            assert!(coprime.clone().all(|a| power_mod(a, power, n) == 1), "{n} {lambda}");
            // No smaller exponent does it for every number, so some number needs all of it.
            let smaller: Vec<u64> = (1..power).filter(|&e| power.is_multiple_of(e)).collect();
            let works = |e: u64| coprime.clone().all(|a| power_mod(a, e, n) == 1);
            assert!(!smaller.iter().any(|&e| works(e)), "{n} {lambda}");
        }
        assert_eq!(moebius(&Integer::from(1), &none).unwrap(), 1);
        let squarefree = [2, 3, 5, 6, 7, 10, 11, 13, 14, 15];
        assert!(squarefree.iter().all(|&n| moebius(&Integer::from(n), &none).unwrap() != 0));
    }

    fn power_mod(a: i64, exponent: u64, n: i64) -> i64 {
        (0..exponent).fold(1, |x, _| x * a % n)
    }

    #[test]
    fn partitions_and_primorials() {
        let none = Limits::none();
        let first = [1u64, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42];
        for (n, &count) in first.iter().enumerate() {
            assert_eq!(partitions(n as u64, &none).unwrap(), Integer::from(count), "{n}");
        }
        assert_eq!(partitions(100, &none).unwrap(), Integer::from(190_569_292u64));
        assert_eq!(primorial(10, false, &none).unwrap(), Integer::from(210));
        assert_eq!(primorial(1, true, &none).unwrap(), Integer::from(2));
        assert!(primorial(0, true, &none).is_err());
        assert_eq!(primorial(0, false, &none).unwrap(), Integer::ONE);
    }

    #[test]
    fn numbers_that_are_not_positive() {
        let none = Limits::none();
        for n in [-5i64, 0] {
            assert!(totient(&Integer::from(n), &none).is_err(), "{n}");
            assert!(moebius(&Integer::from(n), &none).is_err(), "{n}");
        }
        assert!(divisors(&Integer::ZERO, &none).unwrap().is_empty());
        let six: Vec<Integer> = [1, 2, 3, 6].iter().map(|&d| Integer::from(d)).collect();
        assert_eq!(divisors(&Integer::from(-6), &none).unwrap(), six);
    }

    /// Tables whose size does not even fit into a word are refused like any other large table.
    #[test]
    fn gigantic_tables_are_refused() {
        let none = Limits::none();
        let many = primorial(70, true, &none).unwrap();
        let stopped = Err(Error::Stopped(Stop::Memory));
        assert_eq!(divisors(&many, &none), stopped);
        for n in [1 << 59, u64::MAX] {
            assert_eq!(partitions(n, &none).map(|_| Vec::new()), stopped, "{n}");
            assert_eq!(primorial(n, false, &none).map(|_| Vec::new()), stopped, "{n}");
        }
    }

    #[test]
    fn long_primorials_and_their_factors() {
        let none = Limits::none();
        let product = primorial(1000, false, &none).unwrap();
        let mut slow = Integer::ONE;
        crate::Primes::new(0, 1001, &none).for_each(|p| slow *= Integer::from(p.unwrap()));
        assert_eq!(product, slow);
    }
}
