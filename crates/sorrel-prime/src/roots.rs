//! Square roots modulo a prime, a power of a prime, and any number.

use crate::congruence::solve_congruences;
use crate::powers::multiplicity;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;
use sorrel_word::Modulus;

/// A square root of `a` modulo an odd prime p, or nothing if `a` is no square.
///
/// This is the method of Tonelli and Shanks (Shanks, "Five number-theoretic algorithms", 1973):
/// with p - 1 = q 2^s for an odd q, a^((q + 1) / 2) is right up to a root of unity of order 2^s,
/// which powers of a non-square mend one bit at a time.
pub(crate) fn sqrt_mod_prime(a: u64, p: &Modulus) -> Option<u64> {
    let a = p.reduce(a);
    let minus_one = p.value() - 1;
    if a == 0 || p.value() == 2 {
        return Some(a);
    }
    if p.power(a, minus_one / 2) != 1 {
        return None;
    }
    let twos = minus_one.trailing_zeros();
    let odd = minus_one >> twos;
    // Half of all residues are no squares, so this ends soon for a prime.
    let z = (2..p.value()).find(|&z| p.power(z, minus_one / 2) == minus_one)?;
    let (mut order, mut c) = (twos, p.power(z, odd));
    let (mut t, mut root) = (p.power(a, odd), p.power(a, odd.div_ceil(2)));
    while t != 1 {
        // The least i with t^(2^i) = 1, which is below the order.
        let i = (1..order).find(|&i| p.power(t, 1 << i) == 1)?;
        let b = p.power(c, 1 << (order - i - 1));
        (order, c) = (i, p.mul(b, b));
        (t, root) = (p.mul(t, c), p.mul(root, b));
    }
    Some(root)
}

/// A square root of `a` modulo a prime p of any size, or nothing if `a` is no square. The same
/// method as for words, with the halving of the order of t done by squaring.
pub(crate) fn root_mod_prime(a: &Integer, p: &Integer, limits: &Limits) -> Result<Option<Integer>> {
    let a = a.div_rem(p)?.1;
    if let (Some(a), Some(p)) = (a.to_u64(), p.to_u64()) {
        return Ok(sqrt_mod_prime(a, &Modulus::new(p)?).map(Integer::from));
    }
    let less = p - 1;
    if a.is_zero() {
        return Ok(Some(Integer::ZERO));
    }
    if !a.power_mod(&(&less >> 1), p, limits)?.is_one() {
        return Ok(None);
    }
    let odd = &less >> less.trailing_zeros();
    let mut state = (a.power_mod(&odd, p, limits)?, less.trailing_zeros() as u64);
    let mut root = a.power_mod(&(&(&odd + 1) >> 1), p, limits)?;
    let mut shift = non_residue(p, limits)?.power_mod(&odd, p, limits)?;
    while !state.0.is_one() {
        limits.check()?;
        let found = squares_to_one(&state.0, p)?;
        let mender = square_often(&shift, state.1 - found - 1, p)?;
        shift = times(&mender, &mender, p)?;
        state = (times(&state.0, &shift, p)?, found);
        root = times(&root, &mender, p)?;
    }
    Ok(Some(root))
}

/// A number that is no square modulo the prime p, found by the Jacobi symbol.
fn non_residue(p: &Integer, limits: &Limits) -> Result<Integer> {
    // Half of all numbers are no squares, so a few tries are enough.
    for z in 2..1000 {
        limits.check()?;
        if Integer::from(z).jacobi(p)? == -1 {
            return Ok(Integer::from(z));
        }
    }
    Err(Error::invalid("a number that is no square modulo a prime"))
}

/// How often t has to be squared to become 1, which is at least once.
fn squares_to_one(t: &Integer, p: &Integer) -> Result<u64> {
    let mut square = times(t, t, p)?;
    for count in 1..p.bits() as u64 + 1 {
        if square.is_one() {
            return Ok(count);
        }
        square = times(&square, &square, p)?;
    }
    Err(Error::invalid("a square root modulo a number that is not prime"))
}

/// x squared `count` times, modulo p.
fn square_often(x: &Integer, count: u64, p: &Integer) -> Result<Integer> {
    let mut value = x.clone();
    for _ in 0..count {
        value = times(&value, &value, p)?;
    }
    Ok(value)
}

fn times(a: &Integer, b: &Integer, p: &Integer) -> Result<Integer> {
    Ok((a * b).div_rem(p)?.1)
}

/// Every square root of `a` modulo a power of a prime, ascending.
///
/// Where p^j divides `a` and no more, a root is p^(j/2) times a root of the rest, and there is none
/// when j is odd. The roots of a number that p does not divide are lifted from the roots modulo p
/// by Hensel's method, one exponent at a time.
fn roots_mod_power(
    a: &Integer,
    prime: &Integer,
    exponent: u64,
    limits: &Limits,
) -> Result<Vec<Integer>> {
    let power = prime.power(exponent);
    let a = a.div_rem(&power)?.1;
    if a.is_zero() {
        // Every multiple of p^ceil(e/2) is a root, and nothing else is.
        return multiples(&prime.power(exponent.div_ceil(2)), &power, limits);
    }
    let (times, rest) = multiplicity(prime, &a, limits)?;
    if times % 2 == 1 {
        return Ok(Vec::new());
    }
    let (half, left) = (prime.power(times / 2), exponent - times);
    let step = prime.power(exponent - times / 2);
    let mut found = Vec::new();
    for root in roots_of_unit(&rest, prime, left, limits)? {
        let first = &half * root;
        found.extend(multiples(&step, &power, limits)?.into_iter().map(|shift| &first + shift));
    }
    Ok(found)
}

/// The multiples of a step below a bound, from zero on.
pub(crate) fn multiples(step: &Integer, bound: &Integer, limits: &Limits) -> Result<Vec<Integer>> {
    let count = bound.div_rem(step)?.0.to_usize().unwrap_or(usize::MAX);
    let _room = limits.room(count.saturating_mul(32 + bound.bits() / 8))?;
    let mut found = Vec::new();
    let mut value = Integer::ZERO;
    while value < *bound {
        limits.check()?;
        found.push(value.clone());
        value += step;
    }
    Ok(found)
}

/// The square roots of a number that the prime does not divide, modulo a power of it.
fn roots_of_unit(
    a: &Integer,
    prime: &Integer,
    exponent: u64,
    limits: &Limits,
) -> Result<Vec<Integer>> {
    if exponent == 0 {
        return Ok(vec![Integer::ZERO]);
    }
    if prime == &Integer::from(2) {
        return roots_mod_two(a, exponent, limits);
    }
    let Some(first) = root_mod_prime(a, prime, limits)? else {
        return Ok(Vec::new());
    };
    let root = lift(first, a, prime, exponent, limits)?;
    let power = prime.power(exponent);
    Ok(vec![root.clone(), power - root])
}

/// Hensel's lifting: a root modulo p^k becomes one modulo p^(k+1), where the derivative 2 r is
/// invertible because p is odd.
fn lift(
    first: Integer,
    a: &Integer,
    prime: &Integer,
    exponent: u64,
    limits: &Limits,
) -> Result<Integer> {
    let mut root = first;
    for step in 1..exponent {
        limits.check()?;
        let power = prime.power(step + 1);
        let off = (&root * &root - a).div_rem(&power)?.1;
        let mend = off * (&root << 1).inverse_mod(&power)?;
        root = (&root - mend).div_rem(&power)?.1;
    }
    Ok(root)
}

/// The square roots of an odd number modulo a power of two: one for 2, two for 4, and four above,
/// because the numbers coprime to 8 and more are no cyclic group.
fn roots_mod_two(a: &Integer, exponent: u64, limits: &Limits) -> Result<Vec<Integer>> {
    let two = Integer::from(2);
    let power = two.power(exponent);
    if exponent == 1 {
        return Ok(vec![Integer::ONE]);
    }
    if exponent == 2 {
        let is_square = a.div_rem(&power)?.1.is_one();
        return Ok(if is_square { vec![Integer::ONE, Integer::from(3)] } else { Vec::new() });
    }
    let mut root = Integer::ONE;
    for step in 3..exponent {
        limits.check()?;
        if !(&root * &root - a).div_rem(&two.power(step + 1))?.1.is_zero() {
            root += two.power(step - 1);
        }
    }
    if !(&root * &root - a).div_rem(&power)?.1.is_zero() {
        return Ok(Vec::new());
    }
    let shifted = &root + two.power(exponent - 1);
    Ok(vec![root.clone(), &power - root, shifted.clone(), &power - shifted])
}

/// Every square root of `a` modulo n, ascending. A number has roots modulo every power of a prime
/// of n, and the Chinese remainder theorem puts them together.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let roots = sorrel_prime::sqrt_mod(&Integer::from(4), &Integer::from(15), &Limits::none());
/// let values: Vec<i64> = roots.unwrap().iter().map(|r| r.to_i64().unwrap()).collect();
/// assert_eq!(values, [2, 7, 8, 13]);
/// ```
pub fn sqrt_mod(a: &Integer, n: &Integer, limits: &Limits) -> Result<Vec<Integer>> {
    let modulus = n.abs();
    if modulus.is_zero() {
        return Err(Error::invalid("square roots modulo zero"));
    }
    let a = a.div_rem(&modulus)?.1;
    let mut found = vec![Integer::ZERO];
    let mut done = Integer::ONE;
    for (prime, exponent) in crate::factor(&modulus, limits)? {
        let power = prime.power(exponent);
        let here = roots_mod_power(&a, &prime, exponent, limits)?;
        found = join(&found, &done, &here, &power, limits)?;
        done *= power;
    }
    found.sort_unstable();
    Ok(found)
}

/// Puts the roots of two coprime moduli together, which gives one root for each pair.
pub(crate) fn join(
    found: &[Integer],
    done: &Integer,
    here: &[Integer],
    power: &Integer,
    limits: &Limits,
) -> Result<Vec<Integer>> {
    let _room = limits.room(found.len().saturating_mul(here.len()).saturating_mul(32))?;
    let mut all = Vec::new();
    for root in found {
        for other in here {
            let pairs = [(root.clone(), done.clone()), (other.clone(), power.clone())];
            let joined = solve_congruences(&pairs, limits)?;
            all.extend(joined.map(|(value, _)| value));
        }
    }
    Ok(all)
}

/// Whether `a` is a square modulo n.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let none = Limits::none();
/// let test = |a: i64, n: i64| {
///     sorrel_prime::is_quad_residue(&Integer::from(a), &Integer::from(n), &none).unwrap()
/// };
/// assert!(test(2, 7) && !test(3, 7));
/// ```
pub fn is_quad_residue(a: &Integer, n: &Integer, limits: &Limits) -> Result<bool> {
    Ok(!sqrt_mod(a, n, limits)?.is_empty())
}

/// Every square modulo n, ascending.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let all = sorrel_prime::quadratic_residues(&Integer::from(7), &Limits::none()).unwrap();
/// let values: Vec<i64> = all.iter().map(|r| r.to_i64().unwrap()).collect();
/// assert_eq!(values, [0, 1, 2, 4]);
/// ```
pub fn quadratic_residues(n: &Integer, limits: &Limits) -> Result<Vec<Integer>> {
    let modulus = n.abs();
    let Some(bound) = modulus.to_usize() else {
        return Err(Error::unsupported("the squares modulo so large a number"));
    };
    if bound == 0 {
        return Err(Error::invalid("the squares modulo zero"));
    }
    let _room = limits.room(bound.saturating_mul(32))?;
    let mut all: Vec<Integer> = Vec::new();
    for x in 0..bound as u64 {
        limits.check()?;
        all.push((Integer::from(x) * Integer::from(x)).div_rem(&modulus)?.1);
    }
    all.sort_unstable();
    all.dedup();
    Ok(all)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Stop;
    use sorrel_word::is_prime;

    /// Every number modulo every modulus below 100, against a search over all residues.
    #[test]
    fn all_square_roots_of_small_moduli() {
        let none = Limits::none();
        for n in 1..100i64 {
            for a in 0..n {
                let wanted: Vec<i64> = (0..n).filter(|x| x * x % n == a).collect();
                let found = sqrt_mod(&Integer::from(a), &Integer::from(n), &none).unwrap();
                let values: Vec<i64> = found.iter().map(|r| r.to_i64().unwrap_or(-1)).collect();
                assert_eq!(values, wanted, "{a} modulo {n}");
            }
        }
    }

    /// Numbers that need the long way, because they are larger than a word.
    #[test]
    fn square_roots_of_long_numbers() {
        let none = Limits::none();
        let p = Integer::from(10).power(30) + 57;
        for a in [2i64, 3, 5, 7, 11] {
            let square = (Integer::from(a) * Integer::from(a)).div_rem(&p).unwrap().1;
            let roots = sqrt_mod(&square, &p, &none).unwrap();
            assert_eq!(roots.len(), 2, "{a}");
            assert!(roots.iter().all(|r| (r * r).div_rem(&p).unwrap().1 == square), "{a}");
        }
        // Square roots modulo a probable prime that cannot be proven are refused by name.
        let long = crate::proof::tests::out_of_reach();
        let refusal = sqrt_mod(&Integer::from(4), &long, &none).unwrap_err();
        assert!(refusal.to_string().contains("a proof that"), "{refusal}");
    }

    #[test]
    fn all_residues_of_small_primes() {
        for p in (3..400).filter(|&p| is_prime(p)) {
            let modulus = Modulus::new(p).unwrap();
            for a in 0..p {
                let is_square = (0..p).any(|x| x * x % p == a);
                let root = sqrt_mod_prime(a, &modulus);
                assert_eq!(root.is_some(), is_square, "{a} mod {p}");
                assert!(root.is_none_or(|r| modulus.mul(r, r) == a), "{a} mod {p}");
            }
        }
    }

    #[test]
    fn large_primes_with_many_twos() {
        // 2^64 - 2^32 + 1 has p - 1 = (2^32 - 1) 2^32.
        for p in [18_446_744_069_414_584_321u64, 998_244_353, 18_446_744_073_709_551_557] {
            let modulus = Modulus::new(p).unwrap();
            for x in [2u64, 3, 12_345_678_901, p - 2] {
                let x = modulus.reduce(x);
                let a = modulus.mul(x, x);
                let r = sqrt_mod_prime(a, &modulus).unwrap();
                assert!(r == x || r == p - x, "{x} mod {p}");
            }
        }
    }

    #[test]
    fn gigantic_answers_and_limits() {
        let none = Limits::none();
        let stopped = Err(Error::Stopped(Stop::Memory));
        // Zero has 2^100 roots modulo 2^200.
        assert_eq!(sqrt_mod(&Integer::ZERO, &Integer::from(2).power(200), &none), stopped);
        assert_eq!(quadratic_residues(&Integer::from(2).power(60), &none), stopped);
        let late = Limits::none().with_seconds(0.0).unwrap();
        assert!(roots_mod_two(&Integer::from(17), 50, &late).is_err());
    }
}
