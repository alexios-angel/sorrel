//! The order of a number modulo n, primitive roots, discrete logarithms and n-th roots.

use crate::arithmetic::{reduced_totient, totient};
use crate::congruence::solve_congruences;
use crate::factor::factor;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;
use std::collections::HashMap;

/// The smallest exponent e above zero with a^e = 1 modulo n, which needs a coprime to n.
///
/// The order divides Carmichael's function of n, so dividing that by the primes of n as long as
/// the power stays 1 gives it.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let order = sorrel_prime::multiplicative_order(&Integer::from(2), &Integer::from(7), &Limits::none());
/// assert_eq!(order.unwrap(), Integer::from(3));
/// ```
pub fn multiplicative_order(a: &Integer, n: &Integer, limits: &Limits) -> Result<Integer> {
    let modulus = n.abs();
    if modulus.is_one() {
        return Ok(Integer::ONE);
    }
    let a = coprime_to(a, &modulus, "the order")?;
    let mut order = reduced_totient(&modulus, limits)?;
    for (prime, exponent) in factor(&order.clone(), limits)? {
        order = lowered(order, &prime, exponent, (&a, &modulus), limits)?;
    }
    Ok(order)
}

/// Divides the exponent by one of its primes as long as the power stays 1.
fn lowered(
    mut order: Integer,
    prime: &Integer,
    times: u64,
    (a, n): (&Integer, &Integer),
    limits: &Limits,
) -> Result<Integer> {
    for _ in 0..times {
        let Some(smaller) = order.checked_quotient(prime) else { break };
        if !a.power_mod(&smaller, n, limits)?.is_one() {
            break;
        }
        order = smaller;
    }
    Ok(order)
}

/// The number itself modulo n, if it is coprime to n, and otherwise an error that names the call.
fn coprime_to(a: &Integer, modulus: &Integer, what: &str) -> Result<Integer> {
    if modulus.is_zero() {
        return Err(Error::invalid(format!("{what} modulo zero")));
    }
    let a = a.div_rem(modulus)?.1;
    if !a.gcd(modulus).is_one() {
        return Err(Error::invalid(format!(
            "{what} of a number that shares a factor with {modulus}"
        )));
    }
    Ok(a)
}

/// The smallest primitive root of n, or nothing when n has none.
///
/// Only 1, 2, 4, the powers of an odd prime and twice those have one.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let root = sorrel_prime::primitive_root(&Integer::from(9), &Limits::none()).unwrap();
/// assert_eq!(root, Some(Integer::from(2)));
/// ```
pub fn primitive_root(n: &Integer, limits: &Limits) -> Result<Option<Integer>> {
    let modulus = n.abs();
    if modulus.is_zero() {
        return Err(Error::invalid("a primitive root modulo zero"));
    }
    if modulus.is_one() || modulus == Integer::from(2) {
        return Ok(Some(Integer::ONE));
    }
    if !has_primitive_root(&modulus, limits)? {
        return Ok(None);
    }
    let count = totient(&modulus, limits)?;
    let primes: Vec<Integer> = factor(&count, limits)?.into_iter().map(|(p, _)| p).collect();
    let mut candidate = Integer::from(2);
    while candidate < modulus {
        limits.check()?;
        if is_root_of_order(&candidate, &modulus, &count, &primes, limits)? {
            return Ok(Some(candidate));
        }
        candidate += 1;
    }
    Ok(None)
}

/// Whether the numbers coprime to n are the powers of one of them.
fn has_primitive_root(n: &Integer, limits: &Limits) -> Result<bool> {
    let four = Integer::from(4);
    if n == &four {
        return Ok(true);
    }
    let odd = if n.is_even() { n.exact_quotient(&Integer::from(2)) } else { n.clone() };
    if n.is_even() && odd.is_even() {
        return Ok(false);
    }
    Ok(factor(&odd, limits)?.len() == 1)
}

/// Whether a is coprime to n and no smaller power than `count` takes it to 1.
fn is_root_of_order(
    a: &Integer,
    n: &Integer,
    count: &Integer,
    primes: &[Integer],
    limits: &Limits,
) -> Result<bool> {
    if !a.gcd(n).is_one() {
        return Ok(false);
    }
    for prime in primes {
        if a.power_mod(&count.exact_quotient(prime), n, limits)?.is_one() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether a is a primitive root of n, which needs a coprime to n.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let none = Limits::none();
/// let test = |a: i64| {
///     sorrel_prime::is_primitive_root(&Integer::from(a), &Integer::from(7), &none).unwrap()
/// };
/// assert!(test(3) && !test(2));
/// ```
pub fn is_primitive_root(a: &Integer, n: &Integer, limits: &Limits) -> Result<bool> {
    let modulus = n.abs();
    let a = coprime_to(a, &modulus, "a primitive root")?;
    if modulus.is_one() {
        return Ok(true);
    }
    let count = totient(&modulus, limits)?;
    Ok(multiplicative_order(&a, &modulus, limits)? == count)
}

/// The smallest exponent x with base^x = value modulo n, or an error if there is none.
///
/// The exponent is found in each subgroup of prime power order and put together by the Chinese
/// remainder theorem (Pohlig and Hellman, "An improved algorithm for computing logarithms over
/// GF(p)", 1978), with baby steps and giant steps inside each one, which needs the square root of
/// the prime in memory.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let (n, value, base) = (Integer::from(41), Integer::from(15), Integer::from(7));
/// let x = sorrel_prime::discrete_log(&n, &value, &base, &Limits::none()).unwrap();
/// assert_eq!(x, Integer::from(3));
/// ```
pub fn discrete_log(
    n: &Integer,
    value: &Integer,
    base: &Integer,
    limits: &Limits,
) -> Result<Integer> {
    let modulus = n.abs();
    let base = coprime_to(base, &modulus, "a logarithm to a base")?;
    let value = value.div_rem(&modulus)?.1;
    let order = multiplicative_order(&base, &modulus, limits)?;
    let mut pairs = Vec::new();
    for (prime, exponent) in factor(&order, limits)? {
        let where_ = (&prime, exponent, &order);
        pairs.push(part_of_log(&modulus, (&base, &value), where_, limits)?);
    }
    let answer = solve_congruences(&pairs, limits)?;
    let (x, _) = answer.ok_or_else(|| Error::invalid("a logarithm that does not exist"))?;
    match base.power_mod(&x, &modulus, limits)? == value {
        true => Ok(x),
        false => {
            Err(Error::invalid(format!("a logarithm of {value} to the base {base} mod {modulus}")))
        }
    }
}

/// The logarithm in the subgroup of order q^e, and that order, to be put together with the others.
fn part_of_log(
    n: &Integer,
    (base, value): (&Integer, &Integer),
    (prime, exponent, order): (&Integer, u64, &Integer),
    limits: &Limits,
) -> Result<(Integer, Integer)> {
    let power = prime.power(exponent);
    let rest = order.exact_quotient(&power);
    let whole = base.power_mod(&rest, n, limits)?;
    let part = value.power_mod(&rest, n, limits)?;
    Ok((log_in_power(n, &whole, &part, (prime, exponent), limits)?, power))
}

/// The logarithm in a group of order q^e, one digit of the base q at a time.
fn log_in_power(
    n: &Integer,
    base: &Integer,
    value: &Integer,
    (prime, exponent): (&Integer, u64),
    limits: &Limits,
) -> Result<Integer> {
    let generator = base.power_mod(&prime.power(exponent - 1), n, limits)?;
    let mut found = Integer::ZERO;
    for digit in 0..exponent {
        limits.check()?;
        let shifted = (value * base.power_mod(&-found.clone(), n, limits)?).div_rem(n)?.1;
        let here = shifted.power_mod(&prime.power(exponent - 1 - digit), n, limits)?;
        let step = baby_steps(n, &generator, &here, prime, limits)?;
        found += step * prime.power(digit);
    }
    Ok(found)
}

/// The logarithm in a group of prime order, with baby steps and giant steps (Shanks, "Class number,
/// a theory of factorization, and genera", 1971).
fn baby_steps(
    n: &Integer,
    base: &Integer,
    value: &Integer,
    order: &Integer,
    limits: &Limits,
) -> Result<Integer> {
    let (root, is_exact) = order.root(2, limits)?;
    let steps = &root + i64::from(!is_exact);
    let count = steps.to_usize().ok_or_else(|| Error::unsupported("so long a logarithm"))?;
    let _room = limits.room(count.saturating_mul(48))?;
    let (table, giant) = small_steps(n, base, count, limits)?;
    let mut rest = value.clone();
    for step in 0..=count {
        limits.check()?;
        if let Some(small) = table.get(&rest) {
            return Ok(&steps * step as i64 + *small as i64);
        }
        rest = (rest * &giant).div_rem(n)?.1;
    }
    Err(Error::invalid("a logarithm that does not exist"))
}

/// The first `count` powers of the base, and the step that the giant ones go back by.
fn small_steps(
    n: &Integer,
    base: &Integer,
    count: usize,
    limits: &Limits,
) -> Result<(HashMap<Integer, usize>, Integer)> {
    let mut table = HashMap::with_capacity(count);
    let mut power = Integer::ONE;
    for step in 0..count {
        limits.check()?;
        table.entry(power.clone()).or_insert(step);
        power = (power * base).div_rem(n)?.1;
    }
    Ok((table, power.inverse_mod(n)?))
}

/// Every x with x^degree = a modulo a prime p, ascending.
///
/// When the degree is coprime to p - 1 there is one root, which is a power of a. Otherwise the
/// roots come from the logarithm of a to a primitive root, which is only within reach when p - 1
/// has no large prime factor.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let a = Integer::from(11);
/// let roots = sorrel_prime::nthroot_mod(&a, 4, &Integer::from(19), &Limits::none()).unwrap();
/// let values: Vec<i64> = roots.iter().map(|r| r.to_i64().unwrap()).collect();
/// assert_eq!(values, [8, 11]);
/// ```
pub fn nthroot_mod(a: &Integer, degree: u64, p: &Integer, limits: &Limits) -> Result<Vec<Integer>> {
    if !crate::is_prime(p, limits)? {
        return Err(Error::unsupported(format!("n-th roots modulo {p}, which is no prime")));
    }
    if degree == 0 {
        return Err(Error::invalid("a root of degree zero"));
    }
    let a = a.div_rem(p)?.1;
    if a.is_zero() {
        return Ok(vec![Integer::ZERO]);
    }
    let less = p - 1;
    let common = Integer::from(degree).gcd(&less);
    if !a.power_mod(&less.exact_quotient(&common), p, limits)?.is_one() {
        return Ok(Vec::new());
    }
    match common.is_one() {
        true => Ok(vec![a.power_mod(&Integer::from(degree).inverse_mod(&less)?, p, limits)?]),
        false => roots_by_logarithm(&a, degree, p, &common, limits),
    }
}

/// All the roots, from the logarithm of a: the exponents are those of a linear congruence.
fn roots_by_logarithm(
    a: &Integer,
    degree: u64,
    p: &Integer,
    common: &Integer,
    limits: &Limits,
) -> Result<Vec<Integer>> {
    let less = p - 1;
    let generator = primitive_root(p, limits)?;
    let generator = generator.ok_or_else(|| Error::invalid("a prime without a primitive root"))?;
    let logarithm = discrete_log(p, a, &generator, limits)?;
    let rest = less.exact_quotient(common);
    let times = logarithm.exact_quotient(common);
    let first = (times * Integer::from(degree).exact_quotient(common).inverse_mod(&rest)?)
        .div_rem(&rest)?
        .1;
    let mut found = Vec::new();
    let mut exponent = first;
    while exponent < less {
        found.push(generator.power_mod(&exponent, p, limits)?);
        exponent += &rest;
    }
    found.sort_unstable();
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Stop;

    /// Orders and primitive roots for every modulus below 60, against a search.
    #[test]
    fn orders_of_small_moduli() {
        let none = Limits::none();
        for n in 1..60i64 {
            let modulus = Integer::from(n);
            for a in (1..n).filter(|a| gcd(*a, n) == 1) {
                let order = multiplicative_order(&Integer::from(a), &modulus, &none).unwrap();
                let wanted = (1..=n).find(|&e| power_mod(a, e as u64, n) == 1 % n);
                assert_eq!(order.to_i64(), wanted, "{a} modulo {n}");
            }
            let root = primitive_root(&modulus, &none).unwrap();
            assert_eq!(root.is_some(), search_for_root(n).is_some(), "{n}");
            assert_eq!(root.and_then(|r| r.to_i64()), search_for_root(n), "{n}");
        }
    }

    /// The smallest primitive root, found by trying every number.
    fn search_for_root(n: i64) -> Option<i64> {
        let count = (1..=n).filter(|&a| gcd(a, n) == 1).count() as i64;
        if n <= 2 {
            return Some(1);
        }
        (2..n).find(|&a| gcd(a, n) == 1 && (1..count).all(|e| power_mod(a, e as u64, n) != 1))
    }

    fn gcd(a: i64, b: i64) -> i64 {
        if b == 0 { a } else { gcd(b, a % b) }
    }

    fn power_mod(a: i64, exponent: u64, n: i64) -> i64 {
        (0..exponent).fold(1 % n, |x, _| x * a % n)
    }

    #[test]
    fn logarithms_of_small_moduli() {
        let none = Limits::none();
        for n in [7i64, 23, 41, 101, 1009, 65537] {
            let modulus = Integer::from(n);
            let base = primitive_root(&modulus, &none).unwrap().unwrap();
            for value in [2i64, 3, 5, n - 1] {
                let value = Integer::from(value);
                let x = discrete_log(&modulus, &value, &base, &none).unwrap();
                assert_eq!(base.power_mod(&x, &modulus, &none).unwrap(), value, "{value} mod {n}");
            }
        }
        // A base that is no primitive root may have no logarithm at all.
        let (n, base) = (Integer::from(41), Integer::from(10));
        assert!(discrete_log(&n, &Integer::from(3), &base, &none).is_err());
        assert_eq!(discrete_log(&n, &Integer::from(16), &base, &none).unwrap(), Integer::from(3));
    }

    #[test]
    fn roots_of_every_degree() {
        for p in [7i64, 13, 19, 31, 101] {
            for degree in 1..8u64 {
                check_roots(p, degree);
            }
        }
    }

    /// Every root of every number of one degree, against a search.
    fn check_roots(p: i64, degree: u64) {
        let none = Limits::none();
        for a in 1..p {
            let found = nthroot_mod(&Integer::from(a), degree, &Integer::from(p), &none);
            let wanted: Vec<i64> = (0..p).filter(|&x| power_mod(x, degree, p) == a % p).collect();
            let values: Vec<i64> =
                found.unwrap().iter().map(|r| r.to_i64().unwrap_or(-1)).collect();
            assert_eq!(values, wanted, "{a}^(1/{degree}) modulo {p}");
        }
    }

    #[test]
    fn edges_and_refusals() {
        let none = Limits::none();
        let four = Integer::from(4);
        assert!(multiplicative_order(&four, &Integer::from(6), &none).is_err());
        assert_eq!(multiplicative_order(&four, &Integer::ONE, &none).unwrap(), Integer::ONE);
        assert!(primitive_root(&Integer::ZERO, &none).is_err());
        assert_eq!(primitive_root(&Integer::from(8), &none).unwrap(), None);
        assert_eq!(
            nthroot_mod(&Integer::ZERO, 3, &Integer::from(7), &none).unwrap(),
            [Integer::ZERO]
        );
        assert!(nthroot_mod(&four, 0, &Integer::from(7), &none).is_err());
        assert!(nthroot_mod(&four, 2, &Integer::from(8), &none).is_err());
    }

    #[test]
    fn a_logarithm_that_needs_a_gigantic_table() {
        let (none, two) = (Limits::none(), Integer::from(2));
        let refusal = baby_steps(&two.power(127), &two, &two, &two.power(121), &none);
        assert_eq!(refusal, Err(Error::Stopped(Stop::Memory)));
    }
}
