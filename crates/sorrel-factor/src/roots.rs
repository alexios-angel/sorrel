//! Roots in a finite field.

use crate::equal::equal_degrees;
use crate::finite::{FiniteField, SEED};
use sorrel_base::{Error, Limits, Random, Result};
use sorrel_poly::{Poly, PolyDivisor, PolyRing};
use sorrel_ring::Ring;

/// The roots of a polynomial over a finite field with their multiplicities, smallest first.
///
/// Every element of the field with q elements is a root of x^q - x, so gcd(x^q - x, f) is the product
/// of x - r for all roots r, each once. Further gcds with what is left of f find the multiple roots.
pub(crate) fn roots_finite<F: FiniteField>(
    ring: &PolyRing<F>,
    f: &[F::Element],
    limits: &Limits,
) -> Result<Vec<(F::Element, usize)>> {
    if f.is_empty() {
        return Err(Error::invalid("every number is a root of the polynomial 0"));
    }
    let f = ring.monic(f);
    let divisor = PolyDivisor::new(ring, &f, 2 * f.len(), limits)?;
    let x = ring.generator();
    let power = divisor.power(ring, &x, &ring.base().size(), limits)?;
    let linear = ring.gcd(&ring.sub(&power, &x), &f, limits)?;
    if linear.len() <= 1 {
        return Ok(Vec::new());
    }
    let levels = levels(ring, &f, linear.clone(), limits)?;
    let factors = equal_degrees(ring, linear, 1, &mut Random::new(SEED), limits)?;
    let mut roots: Vec<_> = factors.iter().map(|g| count(ring, &levels, g)).collect();
    roots.sort();
    Ok(roots)
}

/// The root of a factor x - r, and how many levels have it. Each root is one of the first level.
fn count<F: FiniteField>(
    ring: &PolyRing<F>,
    levels: &[Poly<F>],
    factor: &[F::Element],
) -> (F::Element, usize) {
    let base = ring.base();
    let root = base.negate(&factor[0]);
    let higher = levels[1..].iter().take_while(|g| base.is_zero(&ring.value(g, &root))).count();
    (root, 1 + higher)
}

/// The products of x - r over the roots r of f whose multiplicity is at least 1, 2, 3, and so on, as
/// long as there are any, from the first one.
fn levels<F: FiniteField>(
    ring: &PolyRing<F>,
    f: &[F::Element],
    first: Poly<F>,
    limits: &Limits,
) -> Result<Vec<Poly<F>>> {
    let mut rest = ring.divide_exactly(f, &first, limits)?;
    let mut levels = vec![first];
    while let Some(last) = levels.last() {
        limits.check()?;
        let next = ring.gcd(&rest, last, limits)?;
        if next.len() <= 1 {
            break;
        }
        rest = ring.divide_exactly(&rest, &next, limits)?;
        levels.push(next);
    }
    Ok(levels)
}
