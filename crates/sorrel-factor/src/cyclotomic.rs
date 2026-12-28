//! Cyclotomic polynomials, and the cyclotomic factors of a polynomial over the integers.
//!
//! The roots of the cyclotomic polynomial Φ_n are the roots of unity of order n. The Graeffe transform
//! of a polynomial has the squares of its roots as roots. A polynomial without square factors divides
//! its transform exactly when squaring maps its roots onto themselves, and then each root is a root of
//! unity of odd order. So common divisors with transforms lead to the product of all factors Φ_n of f
//! with odd n. The same with f(-x) gives those with n = 2 modulo 4, and the even polynomial
//! gcd(f(x), f(-x)) the others (Bradford and Davenport, "Effective tests for cyclotomic polynomials",
//! 1989; Beukers and Smyth, "Cyclotomic points on curves", 2002).

use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{Integers, PrimeField, Ring};

/// The n-th cyclotomic polynomial, whose roots are the roots of unity of order n.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_factor::cyclotomic;
/// use sorrel_int::Integer;
/// let six: Vec<_> = [1, -1, 1].into_iter().map(Integer::from).collect();
/// assert_eq!(cyclotomic(6, &Limits::none()), Ok(six));
/// assert_eq!(cyclotomic(105, &Limits::none()).unwrap()[7], Integer::from(-2));
/// ```
pub fn cyclotomic(n: u64, limits: &Limits) -> Result<Vec<Integer>> {
    if n == 0 {
        return Err(Error::invalid("cyclotomic polynomials start with the first one"));
    }
    // The degree is at least the root of n / 2, so trial division only goes as far as the memory
    // for the answer would allow.
    let least = ((n / 2) as f64).sqrt() as usize;
    let _room = limits.room(least.saturating_mul(size_of::<Integer>()))?;
    let primes = prime_factors(n, limits)?;
    let (degree, stride) = sizes(n, &primes).ok_or_else(too_large)?;
    let _space = limits.room(degree.saturating_mul(stride).saturating_mul(size_of::<Integer>()))?;
    let base = squarefree_cyclotomic(&primes, degree, limits)?;
    // Φ_n(x) = Φ_r(x^(n/r)) for the product r of the primes that divide n.
    let mut spread = vec![Integer::ZERO; (base.len() - 1) * stride + 1];
    base.into_iter().enumerate().for_each(|(i, c)| spread[i * stride] = c);
    Ok(spread)
}

/// φ(r) and n / r for the product r of the primes that divide n.
fn sizes(n: u64, primes: &[u64]) -> Option<(usize, usize)> {
    let radical: u64 = primes.iter().product();
    let degree: u64 = primes.iter().map(|p| p - 1).product();
    Some((usize::try_from(degree).ok()?, usize::try_from(n / radical).ok()?))
}

fn too_large() -> Error {
    Error::invalid("the cyclotomic polynomial is too large")
}

/// The primes that divide n, smallest first, by trial division.
fn prime_factors(mut n: u64, limits: &Limits) -> Result<Vec<u64>> {
    let mut primes = Vec::new();
    let mut d = 2;
    while d <= n / d {
        if d % 65_536 == 1 {
            limits.check()?;
        }
        if take_out(&mut n, d) {
            primes.push(d);
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if n > 1 {
        primes.push(n);
    }
    Ok(primes)
}

/// Divides n by d as often as it goes, and tells whether it went at all.
fn take_out(n: &mut u64, d: u64) -> bool {
    let divides = n.is_multiple_of(d);
    while n.is_multiple_of(d) {
        *n /= d;
    }
    divides
}

/// Φ_r for the product r of distinct primes: for r > 1 it is the product of (1 - x^d)^μ(r/d) over all
/// divisors d of r, as a power series that stops after the degree φ(r).
fn squarefree_cyclotomic(primes: &[u64], degree: usize, limits: &Limits) -> Result<Vec<Integer>> {
    if primes.is_empty() {
        return Ok(vec![Integer::from(-1), Integer::ONE]);
    }
    let mut series = vec![Integer::ZERO; degree + 1];
    series[0] = Integer::ONE;
    for choice in 0..1u64 << primes.len() {
        limits.check()?;
        let chosen = primes.iter().enumerate().filter(|(i, _)| choice >> i & 1 == 1);
        let d = usize::try_from(chosen.map(|(_, p)| *p).product::<u64>()).unwrap_or(usize::MAX);
        if d > degree {
            continue;
        }
        // μ(r/d) is 1 when an even number of primes is left out of d.
        if (primes.len() - choice.count_ones() as usize).is_multiple_of(2) {
            (d..=degree).rev().for_each(|i| series[i] = &series[i] - &series[i - d]);
        } else {
            (d..=degree).for_each(|i| series[i] = &series[i] + &series[i - d]);
        }
    }
    Ok(series)
}

/// The orders n of the cyclotomic factors Φ_n of a polynomial without square factors and without the
/// root 0, smallest first.
pub(crate) fn cyclotomic_orders(
    ring: &PolyRing<Integers>,
    f: &[Integer],
    limits: &Limits,
) -> Result<Vec<u64>> {
    if f.len() <= 1 {
        return Ok(Vec::new());
    }
    let squares = graeffe(ring, f, limits)?;
    let negated: Poly<Integers> = f.iter().enumerate().map(|(i, c)| sign(i, c)).collect();
    let mut orders = odd_orders(ring, f, &squares, limits)?;
    // The roots of unity of order 2n for odd n are those of order n, negated.
    let twice = odd_orders(ring, &negated, &squares, limits)?;
    orders.extend(twice.into_iter().map(|n| 2 * n));
    // Each Φ_n with n divisible by 4 is Φ_(n/2)(x^2), and it divides f(x) and f(-x). The odd orders of
    // the even part in x^2 come from factors that are known already.
    let even = ring.gcd(f, &negated, limits)?;
    let inner: Poly<Integers> = even.into_iter().step_by(2).collect();
    let inner = cyclotomic_orders(ring, &inner, limits)?;
    orders.extend(inner.into_iter().filter(|n| n % 2 == 0).map(|n| 2 * n));
    orders.sort_unstable();
    Ok(orders)
}

/// The coefficient of x^i in f(-x).
fn sign(i: usize, c: &Integer) -> Integer {
    if i % 2 == 1 { -c } else { c.clone() }
}

/// The Graeffe transform up to its sign: with f(x) = a(x^2) + x b(x^2), it is a(x)^2 - x b(x)^2, whose
/// value at x^2 is f(x) f(-x).
fn graeffe(ring: &PolyRing<Integers>, f: &[Integer], limits: &Limits) -> Result<Poly<Integers>> {
    let even: Poly<Integers> = f.iter().step_by(2).cloned().collect();
    let odd: Poly<Integers> = f.iter().skip(1).step_by(2).cloned().collect();
    let odd = ring.moved_up(&ring.multiply(&odd, &odd, limits)?, 1);
    Ok(ring.sub(&ring.multiply(&even, &even, limits)?, &odd))
}

/// The odd n for which Φ_n divides f, given the Graeffe transform of f or of f(-x), which is the same up
/// to its sign.
fn odd_orders(
    ring: &PolyRing<Integers>,
    f: &[Integer],
    squares: &[Integer],
    limits: &Limits,
) -> Result<Vec<u64>> {
    let (mut part, mut squares) = (f.to_vec(), squares.to_vec());
    loop {
        let common = ring.gcd(&part, &squares, limits)?;
        if common.len() <= 1 {
            return Ok(Vec::new());
        }
        if common.len() == part.len() {
            return orders_of_product(&part, limits);
        }
        squares = graeffe(ring, &common, limits)?;
        part = common;
    }
}

/// The orders of the factors of a product of distinct Φ_n with odd n.
///
/// Modulo a prime p above all orders that are possible, the roots of Φ_m are the numbers of order m.
/// So the product is zero at a number z of order n exactly when Φ_n is one of the factors.
fn orders_of_product(g: &[Integer], limits: &Limits) -> Result<Vec<u64>> {
    let most = largest_order(g.len() - 1);
    let sieve = smallest_factors(most, limits)?;
    let (mut left, mut orders) = (g.len() - 1, Vec::new());
    for n in (1..=most).step_by(2) {
        if left == 0 {
            break;
        }
        if n % 256 == 255 {
            limits.check()?;
        }
        let primes = factors_from(&sieve, n);
        let phi = primes.iter().fold(n, |phi, p| phi / p * (p - 1));
        if phi <= left && vanishes(g, n, &primes, most)? {
            orders.push(n as u64);
            left -= phi;
        }
    }
    Ok(orders)
}

/// A number above all n with φ(n) at most the degree. A number with k prime factors is at least the
/// product of the first k primes, and n / φ(n) is at most the product of p / (p - 1) over them.
fn largest_order(degree: usize) -> usize {
    let (mut product, mut phi) = (1u128, 1u128);
    for p in [2u128, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] {
        if phi * (p - 1) > degree as u128 {
            break;
        }
        (product, phi) = (product * p, phi * (p - 1));
    }
    usize::try_from(degree as u128 * product / phi + 1).unwrap_or(usize::MAX)
}

/// The smallest prime factor of each number up to `most`.
fn smallest_factors(most: usize, limits: &Limits) -> Result<Vec<usize>> {
    let _room = limits.room(most.saturating_add(1).saturating_mul(size_of::<usize>()))?;
    let mut sieve: Vec<usize> = (0..=most).collect();
    for d in (2..).take_while(|d| d * d <= most) {
        if sieve[d] == d {
            (d * d..=most).step_by(d).for_each(|i| sieve[i] = sieve[i].min(d));
        }
    }
    Ok(sieve)
}

/// The distinct primes that divide n, from the sieve.
fn factors_from(sieve: &[usize], mut n: usize) -> Vec<usize> {
    let mut primes: Vec<usize> = Vec::new();
    while n > 1 {
        let p = sieve[n];
        if primes.last() != Some(&p) {
            primes.push(p);
        }
        n /= p;
    }
    primes
}

/// Whether g is zero at a number of order n modulo a prime above `most`.
fn vanishes(g: &[Integer], n: usize, primes: &[usize], most: usize) -> Result<bool> {
    let n = n as u64;
    let candidates = (most as u64 / n + 1..).map_while(|k| k.checked_mul(n)?.checked_add(1));
    let field = candidates.filter_map(|p| PrimeField::new(p).ok()).next().ok_or_else(too_large)?;
    let step = (field.modulus().value() - 1) / n;
    let is_root = |z: &u64| primes.iter().all(|q| field.power(z, n / *q as u64) != 1);
    let mut powers = (2..field.modulus().value()).map(|a| field.power(&a, step));
    let z = powers.find(is_root).ok_or_else(too_large)?;
    let value = g.iter().rev().fold(0, |sum, c| field.add(&field.mul(&sum, &z), &field.integer(c)));
    Ok(value == 0)
}

/// Whether a polynomial over the integers is a cyclotomic polynomial.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_factor::is_cyclotomic;
/// use sorrel_int::Integer;
/// let f: Vec<_> = [1, 0, 0, 0, 1].into_iter().map(Integer::from).collect();
/// assert_eq!(is_cyclotomic(&f, &Limits::none()), Ok(true));
/// let g: Vec<_> = [2, 0, 1].into_iter().map(Integer::from).collect();
/// assert_eq!(is_cyclotomic(&g, &Limits::none()), Ok(false));
/// ```
pub fn is_cyclotomic(f: &[Integer], limits: &Limits) -> Result<bool> {
    if f.len() <= 1 || !f[f.len() - 1].is_one() {
        return Ok(false);
    }
    let degree = f.len() - 1;
    let most = largest_order(degree);
    let sieve = smallest_factors(most, limits)?;
    for n in 1..=most {
        limits.check()?;
        let phi = factors_from(&sieve, n).iter().fold(n, |phi, p| phi / p * (p - 1));
        if phi == degree && cyclotomic(n as u64, limits)? == f {
            return Ok(true);
        }
    }
    Ok(false)
}
