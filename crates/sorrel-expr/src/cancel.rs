//! Quotients of polynomials in lowest terms.
//!
//! The form of the answer follows `cancel` in SymPy's `polys/polytools.py` and `PolyElement.cancel` in its
//! `polys/rings.py` (Copyright 2006-2023 SymPy Development Team, BSD licence).

use crate::node::{Expr, Kind};
use crate::polynomials::Polynomials;
use crate::together::gcd_of_numbers;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_mpoly::MPoly;
use sorrel_ring::Ring;
use std::collections::BTreeMap;

/// For each n, the product of all bases of n-th roots in a term: 6 for `sqrt(2)*sqrt(3)*x` and n = 2.
fn roots(term: &Expr, limits: &Limits) -> Result<BTreeMap<Integer, Integer>> {
    let mut found = BTreeMap::new();
    for factor in term.split_number().1 {
        let Kind::Power(base, exponent) = factor.kind() else { continue };
        let (Some(base), Some(exponent)) = (base.as_number(), exponent.as_number()) else {
            continue;
        };
        let (Some(base), Some(times)) = (base.to_integer(), exponent.numerator().to_u64()) else {
            continue;
        };
        *found.entry(exponent.denominator().clone()).or_insert(Integer::ONE) *=
            &base.abs().power_within(times, limits)?;
    }
    Ok(found)
}

/// The largest product of roots that divides every term of a sum, such as `sqrt(3)` for
/// `sqrt(3) + sqrt(15)*x`. For anything else it is 1.
fn common_root(e: &Expr, limits: &Limits) -> Result<Expr> {
    let one = Expr::integer(1);
    if !e.is_sum() {
        return Ok(one);
    }
    let mut terms =
        e.terms()?.iter().map(|term| roots(term, limits)).collect::<Result<Vec<_>>>()?.into_iter();
    let mut common = terms.next().unwrap_or_default();
    for other in terms {
        common = common
            .into_iter()
            .filter_map(|(n, base)| Some((other.get(&n)?.gcd(&base), n)))
            .map(|(base, n)| (n, base))
            .collect();
    }
    common.into_iter().try_fold(one, |product, (n, base)| {
        product.times(&Expr::integer(base).power(&Expr::number(Fraction::new(1, n)?), limits)?)
    })
}

/// A sum divided by the roots that all of its terms have, and the product of these roots.
fn without_roots(e: &Expr, limits: &Limits) -> Result<(Expr, Expr)> {
    let e = e.expand(limits)?;
    let root = common_root(&e, limits)?;
    let rest = if root.is_integer_value(1) { e } else { e.over(&root)?.expand(limits)? };
    Ok((rest, root))
}

impl Polynomials {
    /// Two polynomials from this ring divided by all that they have in common. All coefficients become
    /// integers without a common divisor, and the highest one of the second polynomial is above zero.
    fn lowest_terms(
        &self,
        above: &MPoly<Fraction>,
        below: &MPoly<Fraction>,
        limits: &Limits,
    ) -> Result<[MPoly<Fraction>; 2]> {
        if below.is_empty() {
            return Err(Error::DivisionByZero);
        }
        let [_, above, below] = self.ring().cofactors(above, below, limits)?;
        let mut content = Fraction::ZERO;
        for number in above.coefficients().iter().chain(below.coefficients()) {
            content = gcd_of_numbers(&content, number)?;
        }
        if below.coefficients()[0].is_negative() {
            content = -content;
        }
        let scale = self.ring().constant(content.inverse()?);
        Ok([self.ring().mul(&above, &scale), self.ring().mul(&below, &scale)])
    }
}

/// Numerator and denominator of a quotient of two polynomials in lowest terms, multiplied out. Without
/// variables nothing is changed.
///
/// `generators` says what counts as a variable. When nothing is given, everything does that isn't a number.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_expr::{Expr, lowest_terms};
/// let limits = Limits::none();
/// let [f, g] = ["x**2 - 1", "2 - 2*x"].map(|text| Expr::read(text, &limits));
/// let (above, below) = lowest_terms(&f?, &g?, &[], &limits)?;
/// assert_eq!([above.to_string(), below.to_string()], ["-x - 1", "2"]);
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn lowest_terms(
    above: &Expr,
    below: &Expr,
    generators: &[Expr],
    limits: &Limits,
) -> Result<(Expr, Expr)> {
    let polys = Polynomials::new(&[above.clone(), below.clone()], generators, limits)?;
    if polys.generators().is_empty() {
        return Ok((above.clone(), below.clone()));
    }
    let [f, g] = polys.lowest_terms(&polys.polys()[0], &polys.polys()[1], limits)?;
    Ok((polys.expression(&f, limits)?, polys.expression(&g, limits)?))
}

impl Expr {
    /// The expression as one quotient in lowest terms, multiplied out above and below the line.
    ///
    /// `generators` says what counts as a variable. When nothing is given, everything does that isn't a
    /// number.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let limits = Limits::none();
    /// let f = Expr::read("(2*x**2 - 2)/(x**2 - 2*x + 1)", &limits)?;
    /// assert_eq!(f.cancel(&[], &limits)?.to_string(), "(2*x + 2)/(x - 1)");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn cancel(&self, generators: &[Expr], limits: &Limits) -> Result<Expr> {
        if self.as_number().is_some() {
            return Ok(self.clone());
        }
        let (above, below) = self.together(false, true, limits)?.fraction(limits)?;
        let (above, root_above) = without_roots(&above, limits)?;
        let (below, root_below) = without_roots(&below, limits)?;
        let (mut above, mut below) = lowest_terms(&above, &below, generators, limits)?;
        let roots = root_above.over(&root_below)?;
        if !roots.is_integer_value(1) {
            // The roots may bring back a number that both have.
            let (more_above, more_below) = roots.fraction(limits)?;
            (above, below) = (above.times(&more_above)?, below.times(&more_below)?);
            (above, below) = lowest_terms(&above, &below, generators, limits)?;
        }
        above.over(&below)
    }
}
