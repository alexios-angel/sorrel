//! Equal-degree factorisation: the factors of a polynomial whose factors all have the same degree d.
//!
//! Modulo each factor, the trace a + a^q + ... + a^(q^(d-1)) of a random polynomial a is a random
//! element of the field with q elements. For odd q, its power (q - 1) / 2 is 1 for about half of the
//! factors and -1 or 0 for the others, so a gcd splits them (Cantor and Zassenhaus, "A new algorithm
//! for factoring polynomials over finite fields", 1981). For q = 2^k, the trace on down to the field
//! with 2 elements is 0 or 1 instead. The trace comes from compositions with x^q, which cost far less
//! than the power (q^d - 1) / 2 when d is large (von zur Gathen and Shoup, "Computing Frobenius maps
//! and factoring polynomials", 1992).

use crate::compose::{Powers, mul_mod};
use crate::distinct::sqrt_up;
use crate::finite::FiniteField;
use sorrel_base::{Limits, Random, Result};
use sorrel_int::Integer;
use sorrel_poly::{Poly, PolyDivisor, PolyRing};
use sorrel_ring::Ring;

/// The factors of a monic polynomial whose factors all have degree d, each with 1 as its highest
/// coefficient. The random numbers only decide how long it takes.
pub(crate) fn equal_degrees<F: FiniteField>(
    ring: &PolyRing<F>,
    f: Poly<F>,
    d: usize,
    random: &mut Random,
    limits: &Limits,
) -> Result<Vec<Poly<F>>> {
    let (mut done, mut parts) = (Vec::new(), vec![f]);
    while let Some(part) = parts.pop() {
        if part.len() <= d + 1 {
            done.push(part);
            continue;
        }
        let [first, second] = split(ring, &part, d, random, limits)?;
        parts.extend([first, second]);
    }
    Ok(done)
}

/// Two factors of a product of more than one factor of degree d.
fn split<F: FiniteField>(
    ring: &PolyRing<F>,
    f: &[F::Element],
    d: usize,
    random: &mut Random,
    limits: &Limits,
) -> Result<[Poly<F>; 2]> {
    let divisor = PolyDivisor::new(ring, f, 2 * f.len(), limits)?;
    let size = ring.base().size();
    // For d = 1 the trace is a itself, and x^q isn't needed.
    let frobenius = match d {
        1 => Vec::new(),
        _ => divisor.power(ring, &ring.generator(), &size, limits)?,
    };
    loop {
        limits.check()?;
        let a = random_poly(ring, f.len() - 1, d, random);
        let trace = trace(ring, &divisor, &a, &frobenius, d, limits)?;
        let test = sign(ring, &divisor, &trace, &size, limits)?;
        let common = ring.gcd(&test, f, limits)?;
        if common.len() > 1 && common.len() < f.len() {
            let other = ring.divide_exactly(f, &common, limits)?;
            return Ok([common, other]);
        }
    }
}

/// A random polynomial below this degree. For linear factors over a field of odd size, x + c with a
/// random c splits as well as any, and products with it cost much less. For q = 2^k it doesn't: the
/// trace down to 2 elements is the same at roots that are conjugate over that field.
fn random_poly<F: FiniteField>(
    ring: &PolyRing<F>,
    degree: usize,
    d: usize,
    random: &mut Random,
) -> Poly<F> {
    let base = ring.base();
    if d == 1 && !ring.characteristic().is_even() {
        return ring.trim(vec![base.random_element(random), base.one()]);
    }
    ring.trim((0..degree).map(|_| base.random_element(random)).collect())
}

/// a + a^q + ... + a^(q^(d-1)) modulo f, from `frobenius` = x^q modulo f. With s_k = x^(q^k) and
/// t_k the sum of the first k powers, t_2k = t_k + t_k(s_k) and s_2k = s_k(s_k), while
/// t_(k+1) = a + t_k(x^q) and s_(k+1) = s_k(x^q).
fn trace<F: FiniteField>(
    ring: &PolyRing<F>,
    divisor: &PolyDivisor<F>,
    a: &[F::Element],
    frobenius: &[F::Element],
    d: usize,
    limits: &Limits,
) -> Result<Poly<F>> {
    let (mut sum, mut step) = (divisor.remainder(ring, a, limits)?, frobenius.to_vec());
    let width = sqrt_up(2 * divisor.divisor().len());
    let mut by_frobenius = None;
    for place in (0..usize::BITS - 1 - d.leading_zeros()).rev() {
        let powers = Powers::new(ring, divisor, &step, width, limits)?;
        let [later, twice] = pair(powers.compose(ring, divisor, &[sum.clone(), step], limits)?);
        (sum, step) = (ring.add(&sum, &later), twice);
        if d >> place & 1 == 1 {
            let powers = match by_frobenius.take() {
                Some(powers) => powers,
                None => Powers::new(ring, divisor, frobenius, width, limits)?,
            };
            let [later, next] = pair(powers.compose(ring, divisor, &[sum, step], limits)?);
            (sum, step) = (ring.add(&divisor.remainder(ring, a, limits)?, &later), next);
            by_frobenius = Some(powers);
        }
    }
    Ok(sum)
}

/// The two polynomials of a composition of two.
fn pair<T: Default>(mut list: Vec<T>) -> [T; 2] {
    let second = list.pop().unwrap_or_default();
    [list.pop().unwrap_or_default(), second]
}

/// What has a common factor with some factors of f and not with the others: for odd q, the power
/// (q - 1) / 2 of the trace minus 1, which is 0 where the trace is a square. For q = 2^k, the trace on
/// down to the field with 2 elements, t + t^2 + t^4 + ... + t^(2^(k-1)).
fn sign<F: FiniteField>(
    ring: &PolyRing<F>,
    divisor: &PolyDivisor<F>,
    trace: &[F::Element],
    size: &Integer,
    limits: &Limits,
) -> Result<Poly<F>> {
    if !size.is_even() {
        let half = &(size - 1) >> 1;
        let power = divisor.power(ring, trace, &half, limits)?;
        return Ok(ring.sub(&power, &ring.one()));
    }
    let (mut sum, mut power) = (trace.to_vec(), trace.to_vec());
    for _ in 1..size.trailing_zeros() {
        limits.check()?;
        power = mul_mod(ring, divisor, &power, &power, limits)?;
        sum = ring.add(&sum, &power);
    }
    Ok(sum)
}
