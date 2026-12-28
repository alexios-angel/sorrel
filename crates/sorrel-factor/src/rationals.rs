//! Factoring over the integers and the fractions. Over the fractions, the numerators over one common
//! denominator are factored over the integers, and the denominator goes into the unit.

use crate::Factor;
use crate::factorization::Factorization;
use crate::integers::{
    factor_integers, is_irreducible_integers, rational_roots, square_free_of_integers,
};
use sorrel_base::{Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::PolyRing;
use sorrel_ring::{Integers, Rationals, common_denominator};

impl Factor for Integers {
    fn factor_polys(
        _: &PolyRing<Integers>,
        f: &[Integer],
        limits: &Limits,
    ) -> Result<Factorization<Integers>> {
        factor_integers(f, limits)
    }
    fn square_free_polys(
        _: &PolyRing<Integers>,
        f: &[Integer],
        limits: &Limits,
    ) -> Result<Factorization<Integers>> {
        square_free_of_integers(f, limits)
    }
    fn roots_polys(
        _: &PolyRing<Integers>,
        f: &[Integer],
        limits: &Limits,
    ) -> Result<Vec<(Integer, usize)>> {
        let roots = rational_roots(f, limits)?.into_iter();
        Ok(roots.filter_map(|(root, count)| Some((root.to_integer()?.clone(), count))).collect())
    }
    fn is_irreducible_poly(_: &PolyRing<Integers>, f: &[Integer], limits: &Limits) -> Result<bool> {
        is_irreducible_integers(f, limits)
    }
}

impl Factor for Rationals {
    fn factor_polys(
        _: &PolyRing<Rationals>,
        f: &[Fraction],
        limits: &Limits,
    ) -> Result<Factorization<Rationals>> {
        let (numerators, denominator) = common_denominator(f);
        over_fractions(factor_integers(&numerators, limits)?, denominator)
    }
    fn square_free_polys(
        _: &PolyRing<Rationals>,
        f: &[Fraction],
        limits: &Limits,
    ) -> Result<Factorization<Rationals>> {
        let (numerators, denominator) = common_denominator(f);
        over_fractions(square_free_of_integers(&numerators, limits)?, denominator)
    }
    fn roots_polys(
        _: &PolyRing<Rationals>,
        f: &[Fraction],
        limits: &Limits,
    ) -> Result<Vec<(Fraction, usize)>> {
        rational_roots(&common_denominator(f).0, limits)
    }
    fn is_irreducible_poly(
        _: &PolyRing<Rationals>,
        f: &[Fraction],
        limits: &Limits,
    ) -> Result<bool> {
        is_irreducible_integers(&common_denominator(f).0, limits)
    }
}

/// A factorisation of the numerators as one of the fractions, with the denominator in the unit. The
/// factors keep their order.
fn over_fractions(
    factors: Factorization<Integers>,
    denominator: Integer,
) -> Result<Factorization<Rationals>> {
    let unit = Fraction::new(factors.unit, denominator)?;
    let each = factors.factors.into_iter();
    let factors = each.map(|(g, e)| (g.into_iter().map(Fraction::from).collect(), e)).collect();
    Ok(Factorization { unit, factors })
}
