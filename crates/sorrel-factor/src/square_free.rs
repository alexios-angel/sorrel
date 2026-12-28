//! Square-free factorisation: f = a_1 a_2^2 a_3^3 ..., where the a_i have no square factors and nothing
//! in common.

use crate::finite::FiniteField;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::Ring;

/// The parts a_i with their exponents i, for a monic polynomial over a finite field, without the
/// parts that are 1.
///
/// The derivative misses the factors whose exponent is a multiple of p. They stay behind as a p-th
/// power, whose root is taken and split in the same way (von zur Gathen and Gerhard, "Modern Computer
/// Algebra", third edition, 2013).
pub(crate) fn square_free_finite<F: FiniteField>(
    ring: &PolyRing<F>,
    f: &[F::Element],
    limits: &Limits,
) -> Result<Vec<(Poly<F>, usize)>> {
    let p = ring.characteristic();
    let mut parts = Vec::new();
    let (mut rest, mut scale) = (f.to_vec(), 1usize);
    while rest.len() > 1 {
        let repeated = ring.gcd(&rest, &ring.derivative(&rest), limits)?;
        let free = ring.divide_exactly(&rest, &repeated, limits)?;
        let powers = split_off(ring, free, repeated, scale, &mut parts, limits)?;
        if powers.len() <= 1 {
            break;
        }
        rest = root(ring, &powers, &p, limits)?;
        scale = p.to_usize().and_then(|p| scale.checked_mul(p)).ok_or_else(too_large)?;
    }
    Ok(parts)
}

fn too_large() -> Error {
    Error::invalid("an exponent of a factor is too large")
}

/// Takes the parts out of `repeated = gcd(f, f')`, given `free = f / repeated`: at step i, the
/// factors whose exponent is still above i are those that `free` and `repeated` have in common. What
/// is left at the end are the factors whose exponents are multiples of p.
fn split_off<F: FiniteField>(
    ring: &PolyRing<F>,
    mut free: Poly<F>,
    mut repeated: Poly<F>,
    scale: usize,
    parts: &mut Vec<(Poly<F>, usize)>,
    limits: &Limits,
) -> Result<Poly<F>> {
    let mut exponent = scale;
    while free.len() > 1 {
        let common = ring.gcd(&free, &repeated, limits)?;
        let part = ring.divide_exactly(&free, &common, limits)?;
        if part.len() > 1 {
            parts.push((part, exponent));
        }
        repeated = ring.divide_exactly(&repeated, &common, limits)?;
        free = common;
        exponent = exponent.checked_add(scale).ok_or_else(too_large)?;
    }
    Ok(repeated)
}

/// The p-th root of a polynomial in x^p: each coefficient c becomes c^(q / p), whose p-th power is c.
fn root<F: FiniteField>(
    ring: &PolyRing<F>,
    f: &[F::Element],
    p: &Integer,
    limits: &Limits,
) -> Result<Poly<F>> {
    let step = p.to_usize().ok_or_else(too_large)?;
    let exponent = ring.base().size().exact_quotient(p);
    let coefficients = f.iter().step_by(step);
    let roots = coefficients.map(|c| ring.base().power_long(c, &exponent, limits));
    Ok(ring.trim(roots.collect::<Result<_>>()?))
}
