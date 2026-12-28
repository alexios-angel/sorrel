//! The factors of a polynomial over the integers modulo a few small primes, which tell how many factors
//! it can have over the integers and of which degrees.

use crate::distinct::distinct_degrees;
use crate::equal::equal_degrees;
use crate::finite::SEED;
use sorrel_base::{Limits, Random, Result};
use sorrel_int::Integer;
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{PrimeField, Ring};

/// How many primes are tried, as in FLINT. Each gives the degrees that factors over the integers can
/// have, and the prime with the fewest factors is chosen.
const PRIMES: usize = 3;

/// The products of the factors of each degree modulo a prime, by degree.
type Parts = Vec<(usize, Poly<PrimeField>)>;

/// The prime with the fewest factors so far, with its parts.
type Best = Option<(PrimeField, Parts)>;

/// The factors modulo a prime, with 1 as their highest coefficients, and the degrees that factors over
/// the integers can have, as what each prime tried allows.
pub(crate) struct Images {
    pub field: PrimeField,
    pub factors: Vec<Vec<u64>>,
    pub degrees: Vec<bool>,
}

/// The factors of f modulo the best of a few primes, or nothing if f is shown to have no factors: for
/// f without square factors and without the root 0, of degree 2 or more. The primes divide neither
/// the highest nor the lowest coefficient, nor the discriminant (Musser, "Multivariate polynomial
/// factorization", 1975). As in FLINT, the factors modulo p then have units as lowest coefficients.
pub(crate) fn images(f: &[Integer], limits: &Limits) -> Result<Option<Images>> {
    let degree = f.len() - 1;
    let (degrees, best) = try_primes(f, limits)?;
    let Some((field, parts)) = best.filter(|_| degrees[1..degree].contains(&true)) else {
        return Ok(None);
    };
    let ring = PolyRing::new(field, "x");
    let (mut random, mut factors) = (Random::new(SEED), Vec::new());
    for (d, product) in parts {
        factors.extend(equal_degrees(&ring, product, d, &mut random, limits)?);
    }
    Ok(Some(Images { field, factors, degrees }))
}

/// The degrees that factors can have, as a few good primes say, and the prime with the fewest factors.
fn try_primes(f: &[Integer], limits: &Limits) -> Result<(Vec<bool>, Best)> {
    let degree = f.len() - 1;
    let mut degrees = vec![true; degree + 1];
    let (mut best, mut tried): (Best, usize) = (None, 0);
    for field in (2..).filter_map(|p| PrimeField::new(p).ok()) {
        if tried == PRIMES || degrees[1..degree].iter().all(|&is_possible| !is_possible) {
            break;
        }
        let Some(parts) = parts_modulo(&field, f, limits)? else { continue };
        tried += 1;
        let sums = sums(&parts, degree);
        degrees.iter_mut().zip(sums).for_each(|(is_possible, sum)| *is_possible &= sum);
        if best.as_ref().is_none_or(|(_, before)| count(&parts) < count(before)) {
            best = Some((field, parts));
        }
    }
    Ok((degrees, best))
}

/// The products of the factors of each degree of f modulo p, if p is a good prime for f.
fn parts_modulo(field: &PrimeField, f: &[Integer], limits: &Limits) -> Result<Option<Parts>> {
    let ring = PolyRing::new(*field, "x");
    let image = ring.trim(f.iter().map(|c| field.integer(c)).collect());
    if image.len() != f.len() || field.is_zero(&image[0]) {
        return Ok(None);
    }
    let image = ring.monic(&image);
    if ring.gcd(&image, &ring.derivative(&image), limits)?.len() > 1 {
        return Ok(None);
    }
    Ok(Some(distinct_degrees(&ring, &image, false, limits)?))
}

/// How many factors there are.
fn count(parts: &[(usize, Poly<PrimeField>)]) -> usize {
    parts.iter().map(|(d, product)| (product.len() - 1) / d).sum()
}

/// Which degrees from 0 to `degree` are sums of the degrees of some of the factors.
fn sums(parts: &[(usize, Poly<PrimeField>)], degree: usize) -> Vec<bool> {
    let mut sums = vec![false; degree + 1];
    sums[0] = true;
    for (d, product) in parts {
        for _ in 0..(product.len() - 1) / d {
            (*d..=degree).rev().for_each(|i| sums[i] |= sums[i - d]);
        }
    }
    sums
}
