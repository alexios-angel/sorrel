//! Factoring over the integers.
//!
//! The content and the square factors come out first, then the cyclotomic factors. The rest is factored
//! modulo a small prime, the factors are lifted to a power of the prime that is large enough to show
//! the coefficients of any factor over the integers, and products of them are tried. When there are
//! many factors modulo the prime, a lattice shows which products to take instead.

use crate::cyclotomic::{cyclotomic, cyclotomic_orders};
use crate::factorization::Factorization;
use crate::hensel::lift;
use crate::images::images;
use crate::knapsack::knapsack;
use crate::recombine::{norm, recombine};
use crate::roots::roots_finite;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{Integers, PrimeField, QQ, Ring, ZZ};

/// The factorisation over the integers. The unit is the common factor of the coefficients, with the
/// sign of the highest one.
pub(crate) fn factor_integers(f: &[Integer], limits: &Limits) -> Result<Factorization<Integers>> {
    let ring = PolyRing::new(ZZ, "x");
    if f.is_empty() {
        return Ok(Factorization::new(Integer::ZERO, Vec::new()));
    }
    let (unit, f) = ring.primitive_part(f);
    let zeros = f.iter().take_while(|c| c.is_zero()).count();
    let mut factors = Vec::new();
    if zeros > 0 {
        factors.push((ring.generator(), zeros));
    }
    for (part, exponent) in square_free_integers(&ring, &f[zeros..], limits)? {
        let each = factor_square_free(&ring, part, limits)?;
        factors.extend(each.into_iter().map(|g| (g, exponent)));
    }
    Ok(Factorization::new(unit, factors))
}

/// The square-free factorisation over the integers, with the same unit as the factorisation.
pub(crate) fn square_free_of_integers(
    f: &[Integer],
    limits: &Limits,
) -> Result<Factorization<Integers>> {
    let ring = PolyRing::new(ZZ, "x");
    if f.is_empty() {
        return Ok(Factorization::new(Integer::ZERO, Vec::new()));
    }
    let (unit, f) = ring.primitive_part(f);
    Ok(Factorization::by_exponents(unit, square_free_integers(&ring, &f, limits)?))
}

/// The parts a_i with their exponents i of f = a_1 a_2^2 a_3^3 ..., without the parts that are 1, for f
/// without a common factor of its coefficients and with a highest coefficient above zero. The parts
/// have the same form (Yun, "On square-free decomposition algorithms", 1976).
fn square_free_integers(
    ring: &PolyRing<Integers>,
    f: &[Integer],
    limits: &Limits,
) -> Result<Vec<(Poly<Integers>, usize)>> {
    let mut parts = Vec::new();
    if f.len() <= 1 {
        return Ok(parts);
    }
    let slope = ring.derivative(f);
    let common = ring.gcd(f, &slope, limits)?;
    let mut rest = ring.divide_exactly(f, &common, limits)?;
    let slope = ring.divide_exactly(&slope, &common, limits)?;
    let mut change = ring.sub(&slope, &ring.derivative(&rest));
    for exponent in 1.. {
        if rest.len() <= 1 {
            break;
        }
        limits.check()?;
        let part = ring.gcd(&rest, &change, limits)?;
        rest = ring.divide_exactly(&rest, &part, limits)?;
        change = ring.sub(&ring.divide_exactly(&change, &part, limits)?, &ring.derivative(&rest));
        if part.len() > 1 {
            parts.push((part, exponent));
        }
    }
    Ok(parts)
}

/// The factors of a polynomial without square factors and without the root 0, whose coefficients have
/// no common factor and whose highest coefficient is above zero.
fn factor_square_free(
    ring: &PolyRing<Integers>,
    f: Poly<Integers>,
    limits: &Limits,
) -> Result<Vec<Poly<Integers>>> {
    let (mut found, mut rest) = (Vec::new(), f);
    if rest.len() > 2 {
        for n in cyclotomic_orders(ring, &rest, limits)? {
            let factor = cyclotomic(n, limits)?;
            rest = ring.divide_exactly(&rest, &factor, limits)?;
            found.push(factor);
        }
    }
    if rest.len() > 1 {
        found.extend(zassenhaus(rest, limits)?);
    }
    Ok(found)
}

/// With more factors modulo a prime than this, the knapsack method takes the place of trying their
/// products. FLINT switches at the same number. Measured: the irreducible polynomial of degree 32
/// whose roots are the sums of plus or minus the square roots of 2, 3, 5, 7 and 11 has 16 factors
/// modulo the prime chosen, and took 2.8 ms by trying products and 2.7 ms by the knapsack method; a
/// product of four polynomials of degree 50 with 13 factors took 106 ms and 28 ms.
const MOST_TRIED: usize = 8;

/// The factors of a polynomial as above, from its factors modulo a power of a prime.
fn zassenhaus(f: Poly<Integers>, limits: &Limits) -> Result<Vec<Poly<Integers>>> {
    if f.len() <= 2 {
        return Ok(vec![f]);
    }
    let Some(images) = images(&f, limits)? else {
        return Ok(vec![f]);
    };
    let bound = coefficient_bound(&f, limits)?;
    let p = Integer::from(images.field.modulus().value());
    let (modulus, exponent) = power_above(&p, &(&bound << 1));
    if images.factors.len() > MOST_TRIED {
        return knapsack(&f, &images.field, images.factors, exponent, limits);
    }
    let local = lift(&f, &images.field, images.factors, exponent, limits)?;
    recombine(f, local, &modulus, &images.degrees, limits)
}

/// A bound of the coefficients of c g for each factor g of f of a lower degree, where c is the highest
/// coefficient of f / g. A factor of degree d has coefficients of at most C(d, j) times its Mahler
/// measure, which is at most the length of f, also after c is put in (Mignotte, "An inequality about
/// factors of polynomials", 1974).
pub(crate) fn coefficient_bound(f: &[Integer], limits: &Limits) -> Result<Integer> {
    let degree = f.len() - 2;
    Ok(binomial(degree, degree / 2) * norm(f, limits)?)
}

/// The binomial coefficient C(n, k).
fn binomial(n: usize, k: usize) -> Integer {
    let step =
        |c: Integer, i: usize| (c * Integer::from(n - i)).exact_quotient(&Integer::from(i + 1));
    (0..k).fold(Integer::ONE, step)
}

/// The first power of p above the bound, and its exponent.
fn power_above(p: &Integer, bound: &Integer) -> (Integer, u64) {
    let (mut power, mut exponent) = (p.clone(), 1);
    while power <= *bound {
        power = &power * p;
        exponent += 1;
    }
    (power, exponent)
}

/// Whether a polynomial over the integers has no factors but itself, its content left out.
pub(crate) fn is_irreducible_integers(f: &[Integer], limits: &Limits) -> Result<bool> {
    let factors = factor_integers(f, limits)?;
    Ok(matches!(factors.factors.as_slice(), [(_, 1)]))
}

/// The rational roots of a polynomial over the integers with their multiplicities, smallest first.
pub(crate) fn rational_roots(f: &[Integer], limits: &Limits) -> Result<Vec<(Fraction, usize)>> {
    if f.is_empty() {
        return Err(Error::invalid("every number is a root of the polynomial 0"));
    }
    let ring = PolyRing::new(ZZ, "x");
    let (_, f) = ring.primitive_part(f);
    let zeros = f.iter().take_while(|c| c.is_zero()).count();
    let mut roots = Vec::new();
    if zeros > 0 {
        roots.push((Fraction::from(0), zeros));
    }
    for (part, exponent) in square_free_integers(&ring, &f[zeros..], limits)? {
        let each = roots_of_part(&part, limits)?;
        roots.extend(each.into_iter().map(|root| (root, exponent)));
    }
    roots.sort();
    Ok(roots)
}

/// The rational roots of a polynomial without square factors and without the root 0.
///
/// A root a / b in lowest terms makes b x - a a factor, so b divides the highest coefficient c, and
/// modulo p the factor is x - r for a root r. Lifted to modulo P, c r is c a / b, which is at most
/// |c| + max |f_i| in size, so a P above four times the largest coefficient shows it.
fn roots_of_part(f: &[Integer], limits: &Limits) -> Result<Vec<Fraction>> {
    let top = &f[f.len() - 1];
    if f.len() == 2 {
        return Ok(vec![Fraction::new(-&f[0], top.clone())?]);
    }
    let (field, local) = local_roots(f, limits)?;
    if local.is_empty() {
        return Ok(Vec::new());
    }
    let largest = f.iter().map(Integer::abs).max().unwrap_or_default();
    let p = Integer::from(field.modulus().value());
    let (modulus, exponent) = power_above(&p, &(&largest << 2));
    let lifted = lift(f, &field, local, exponent, limits)?;
    let linear = lifted.iter().filter(|g| g.len() == 2);
    let candidates = linear.map(|g| candidate(top, &g[0], &modulus));
    only_roots(f, candidates.collect::<Result<Vec<_>>>()?)
}

/// The candidates that are roots of f.
fn only_roots(f: &[Integer], candidates: Vec<Fraction>) -> Result<Vec<Fraction>> {
    let over: Vec<Fraction> = f.iter().map(|c| Fraction::from(c.clone())).collect();
    let ring = PolyRing::new(QQ, "x");
    Ok(candidates.into_iter().filter(|root| ring.value(&over, root).is_zero()).collect())
}

/// The root that a factor x + c modulo the modulus stands for, as above.
fn candidate(top: &Integer, c: &Integer, modulus: &Integer) -> Result<Fraction> {
    let (_, low) = (top * c).div_rem(modulus)?;
    let low = if low > (modulus >> 1) { low - modulus } else { low };
    Fraction::new(-low, top.clone())
}

/// A prime that divides neither the highest coefficient nor the discriminant, with the factors x - r
/// for the roots r modulo it, and the product of the other factors last.
fn local_roots(f: &[Integer], limits: &Limits) -> Result<(PrimeField, Vec<Vec<u64>>)> {
    for field in (2..).filter_map(|p| PrimeField::new(p).ok()) {
        let ring = PolyRing::new(field, "x");
        let image = ring.trim(f.iter().map(|c| field.integer(c)).collect());
        if image.len() != f.len() || ring.gcd(&image, &ring.derivative(&image), limits)?.len() > 1 {
            continue;
        }
        let image = ring.monic(&image);
        let roots: Vec<u64> =
            roots_finite(&ring, &image, limits)?.into_iter().map(|(r, _)| r).collect();
        let linear = ring.from_roots(&roots, limits)?;
        let rest = ring.divide_exactly(&image, &linear, limits)?;
        let mut local: Vec<Vec<u64>> = roots.iter().map(|r| vec![field.negate(r), 1]).collect();
        if rest.len() > 1 && !local.is_empty() {
            local.push(rest);
        }
        return Ok((field, local));
    }
    Err(Error::unsupported("polynomials that are bad modulo every prime"))
}
