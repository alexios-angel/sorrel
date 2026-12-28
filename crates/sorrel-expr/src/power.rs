//! Powers in their simple form.
//!
//! When a power of a power or of a product may be taken apart follows `Pow.__new__`, `Pow._eval_power` and
//! `Pow._eval_expand_power_base` in SymPy's `core/power.py` (Copyright 2006-2023 SymPy Development Team, BSD
//! licence). For numbers that may be complex, `sqrt(x*y)` isn't always `sqrt(x)*sqrt(y)`.

use crate::node::{Constant, Expr, Kind, Product};
use crate::roots::{root_of_number, whole_power};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};

impl Expr {
    /// This to a power.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// use sorrel_int::Fraction;
    /// let (limits, half) = (Limits::none(), Expr::number(Fraction::new(1, 2)?));
    /// assert_eq!(Expr::integer(12).power(&half, &limits)?.to_string(), "2*sqrt(3)");
    /// let square = Expr::symbol("x").power(&Expr::integer(2), &limits)?;
    /// // This isn't x when x is negative.
    /// assert_eq!(square.power(&half, &limits)?.to_string(), "sqrt(x**2)");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn power(&self, exponent: &Expr, limits: &Limits) -> Result<Expr> {
        if exponent.is_integer_value(0) {
            return Ok(Expr::integer(1));
        }
        if exponent.is_integer_value(1) {
            return Ok(self.clone());
        }
        let simpler = match self.kind() {
            Kind::Number(base) => power_of_number(base, exponent, limits)?,
            Kind::Constant(Constant::I) => power_of_i(exponent)?,
            Kind::Power(..) => {
                let (base, inner) = self.base_and_exponent()?;
                power_of_power(&base, &inner, exponent, limits)?
            }
            Kind::Product(product) => power_of_product(product, exponent, limits)?,
            Kind::Sum(_) if exponent.is_integer_value(-1) => self.inverse_of_complex()?,
            _ => None,
        };
        simpler.map_or_else(|| self.plain_power(exponent), Ok)
    }

    /// A power that isn't looked at any further.
    fn plain_power(&self, exponent: &Expr) -> Result<Expr> {
        Expr::from_kind(Kind::Power(self.clone(), exponent.clone()))
    }

    /// The base and the exponent, where `(1/2)**x` counts as `2**(-x)`.
    pub(crate) fn base_and_exponent(&self) -> Result<(Expr, Expr)> {
        let (base, exponent) = self.split_power();
        let Some(exponent) = exponent else { return Ok((base.clone(), Expr::integer(1))) };
        match base.as_number() {
            Some(x) if x.numerator().is_one() && !x.denominator().is_one() => {
                Ok((Expr::integer(x.denominator().clone()), exponent.negated()?))
            }
            _ => Ok((base.clone(), exponent.clone())),
        }
    }

    /// The square root.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// assert_eq!(Expr::integer(-4).square_root()?.to_string(), "2*I");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn square_root(&self) -> Result<Expr> {
        let half = Fraction::from_reduced_parts(Integer::ONE, Integer::from(2));
        self.power(&Expr::number(half), &Limits::none())
    }

    /// Real and imaginary part of `3 + 4*I`, if both are fractions and none is zero.
    pub(crate) fn complex_parts(&self) -> Option<(Fraction, Fraction)> {
        let Kind::Sum(sum) = self.kind() else { return None };
        match &sum.terms[..] {
            [(term, factor)] if matches!(term.kind(), Kind::Constant(Constant::I)) => {
                Some((sum.number.clone(), factor.clone()))
            }
            _ => None,
        }
    }

    /// `1/(3 + 4*I)` is `(3 - 4*I)/25`.
    fn inverse_of_complex(&self) -> Result<Option<Expr>> {
        let Some((real, imaginary)) = self.complex_parts() else { return Ok(None) };
        let size = &(&real * &real) + &(&imaginary * &imaginary);
        let other = Expr::constant(Constant::I).with_number(&-imaginary)?;
        let conjugate = Expr::number(real).plus(&other)?;
        conjugate.with_number(&size.inverse()?).map(Some)
    }
}

fn power_of_number(base: &Fraction, exponent: &Expr, limits: &Limits) -> Result<Option<Expr>> {
    if let Some(number) = exponent.as_number() {
        return match number.to_integer() {
            Some(whole) => whole_power(base, whole, limits).map(|x| Some(Expr::number(x))),
            None if base.is_zero() && number.is_negative() => Err(Error::DivisionByZero),
            None if base.is_zero() => Ok(Some(Expr::integer(0))),
            None => root_of_number(base, number, limits).map(Some),
        };
    }
    let known = |name| exponent.is_known(name);
    if *base == Fraction::ONE {
        return Ok(Some(Expr::integer(1)));
    }
    if base.is_zero() && known("positive") {
        return Ok(Some(Expr::integer(0)));
    }
    if base.is_zero() && known("negative") {
        return Err(Error::DivisionByZero);
    }
    // A positive number in front of the exponent changes nothing for 0.
    let (factor, rest) = exponent.number_and_rest()?;
    if base.is_zero() && !factor.is_negative() && factor != Fraction::ONE {
        return Expr::integer(0).power(&rest, limits).map(Some);
    }
    if base.is_negative() && known("even") {
        return Expr::number(base.abs()).power(exponent, limits).map(Some);
    }
    if base.is_negative() && matches!(exponent.kind(), Kind::Symbol(_)) && known("odd") {
        return Expr::number(base.abs()).power(exponent, limits)?.negated().map(Some);
    }
    Ok(None)
}

/// The powers of `I` repeat after four steps, and only its square changes the sign: `I**(5/2)` is
/// `-sqrt(I)`.
fn power_of_i(exponent: &Expr) -> Result<Option<Expr>> {
    let Some(number) = exponent.as_number() else { return Ok(None) };
    let two = Fraction::from(2);
    let twos = number.divide(&two)?.floor();
    let rest = number - &(&Fraction::from(twos.clone()) * &two);
    let base = Expr::constant(Constant::I);
    let power = if rest.is_zero() {
        Expr::integer(1)
    } else if rest == Fraction::ONE {
        base
    } else {
        base.plain_power(&Expr::number(rest))?
    };
    if twos.is_even() { Ok(Some(power)) } else { power.negated().map(Some) }
}

/// `(b**e)**n` is `b**(e*n)` if n is whole. For other n that needs to know more about b and e.
fn power_of_power(b: &Expr, e: &Expr, n: &Expr, limits: &Limits) -> Result<Option<Expr>> {
    let together = |base: &Expr| base.power(&e.times(n)?, limits).map(Some);
    let is_small = e.as_number().is_some_and(|e| e.abs() < Fraction::ONE);
    if n.is_known("integer") || is_small || b.is_known("nonnegative") && e.is_known("real") {
        return together(b);
    }
    let is_half = n.as_number().is_some_and(|n| *n.denominator() == 2);
    if e.is_integer_value(-1) && is_half {
        match b.facts().is("negative") {
            Some(true) => {
                let minus = Expr::integer(-1).power(n, limits)?;
                let size = b.negated()?.power(&n.negated()?, limits)?;
                return minus.times(&size).map(Some);
            }
            Some(false) => return together(b),
            None => {}
        }
    }
    if e.is_known("even") && b.is_known("real") {
        return together(&Expr::function("Abs", vec![b.clone()])?);
    }
    Ok(None)
}

fn power_of_product(product: &Product, exponent: &Expr, limits: &Limits) -> Result<Option<Expr>> {
    let Some(number) = exponent.as_number() else { return Ok(None) };
    if number.to_integer().is_none() {
        let root = root_of_imaginary(product, number, limits)?;
        return root.map_or_else(|| root_of_product(product, exponent, limits), Ok).map(Some);
    }
    let mut parts = vec![Expr::number(product.number.clone())];
    parts.extend_from_slice(&product.factors);
    let powers = parts.iter().map(|part| part.power(exponent, limits));
    Expr::product(&powers.collect::<Result<Vec<_>>>()?, limits).map(Some)
}

/// `sqrt(8*I)` is `2*(1 + I)`, because the square of `1 + I` is `2*I`.
fn root_of_imaginary(
    product: &Product,
    exponent: &Fraction,
    limits: &Limits,
) -> Result<Option<Expr>> {
    let is_imaginary = matches!(&product.factors[..], [i] if *i == Expr::constant(Constant::I));
    if !is_imaginary || *exponent.denominator() != 2 {
        return Ok(None);
    }
    let half = product.number.abs().divide(&Fraction::from(2))?;
    let [above, below] = [half.numerator(), half.denominator()].map(|n| n.root(2, limits));
    let ((above, true), (below, true)) = (above?, below?) else { return Ok(None) };
    let twice = Expr::integer(exponent.numerator().clone());
    let sign = if product.number.is_negative() { -Fraction::ONE } else { Fraction::ONE };
    let sum = Expr::integer(1).plus(&Expr::constant(Constant::I).with_number(&sign)?)?;
    let size = whole_power(&Fraction::new(above, below)?, exponent.numerator(), limits)?;
    sum.power(&twice, limits)?.with_number(&size).map(Some)
}

/// Takes the factors that aren't negative out of a root. The others have to stay under it together.
pub(crate) fn root_of_product(product: &Product, exponent: &Expr, limits: &Limits) -> Result<Expr> {
    let (mut outside, mut negative, mut inside) = (Vec::new(), Vec::new(), Vec::new());
    for factor in &product.factors {
        match factor.facts().is("nonnegative") {
            Some(true) => outside.push(factor.clone()),
            Some(false) if factor.is_known("real") => negative.push(factor.clone()),
            _ => inside.push(factor.clone()),
        }
    }
    // Two negative factors make a positive one.
    let mut is_negative = product.number.is_negative();
    let is_odd = (negative.len() + usize::from(is_negative)) % 2 == 1;
    if negative.len() + usize::from(is_negative) > 1 {
        for factor in negative.drain(..) {
            outside.push(factor.negated()?);
        }
        is_negative = is_odd;
    }
    inside.append(&mut negative);
    let size = product.number.abs();
    if inside.is_empty() && is_negative {
        outside.push(Expr::number(-size));
    } else {
        outside.push(Expr::number(size));
        if is_negative {
            inside.push(Expr::integer(-1));
        }
    }
    let mut factors = Vec::with_capacity(outside.len() + 1);
    for factor in outside {
        // A product here is -s with a negative s. Taking it apart again would never end.
        let is_done = matches!(factor.kind(), Kind::Product(_));
        let power =
            if is_done { factor.plain_power(exponent) } else { factor.power(exponent, limits) };
        factors.push(power?);
    }
    if !inside.is_empty() {
        factors.push(under_root(&Expr::product(&inside, limits)?, exponent, limits)?);
    }
    Expr::product(&factors, limits)
}

/// A root of something from which nothing more can be taken out.
fn under_root(inside: &Expr, exponent: &Expr, limits: &Limits) -> Result<Expr> {
    match inside.kind() {
        Kind::Product(_) => inside.plain_power(exponent),
        _ => inside.power(exponent, limits),
    }
}
