//! Brings sums to a common denominator, without looking for common factors of the sums in them.
//!
//! What counts as a factor follows `together`, `gcd_terms`, `Term` and `Factors` in SymPy's
//! `polys/rationaltools.py` and `core/exprtools.py` (Copyright 2006-2023 SymPy Development Team, BSD
//! licence). The functions are written anew in Rust, for factors that commute.

use crate::functions::call;
use crate::node::{Constant, Expr, Kind};
use sorrel_base::{Limits, Result};
use sorrel_int::{Fraction, Integer};
use std::collections::BTreeMap;

/// Bases with exponents above zero.
type Powers = BTreeMap<Expr, Integer>;

/// A number times powers above the fraction line and below it. No base is on both sides.
#[derive(Clone)]
struct Term {
    number: Fraction,
    above: Powers,
    below: Powers,
}

/// A power as a base and a whole exponent: `x**(-2*y/3)` is `x**(y/3)` to the power of -2.
pub(crate) fn with_whole_exponent(e: &Expr, limits: &Limits) -> Result<(Expr, Integer)> {
    let (base, exponent) = e.base_and_exponent()?;
    let (number, rest) = exponent.number_and_rest()?;
    if number == Fraction::ONE && !rest.is_integer_value(1) {
        return Ok((e.clone(), Integer::ONE));
    }
    let rest = rest.over(&Expr::integer(number.denominator().clone()))?;
    Ok((base.power(&rest, limits)?, number.numerator().clone()))
}

/// The largest number of which both are whole multiples.
pub(crate) fn gcd_of_numbers(a: &Fraction, b: &Fraction) -> Result<Fraction> {
    let below = a.denominator().lcm(b.denominator());
    Fraction::new(a.numerator().gcd(b.numerator()), below)
}

/// What both have, with the smaller exponent.
fn common(a: &Powers, b: &Powers) -> Powers {
    let both = |(base, own): (&Expr, &Integer)| Some((base.clone(), own.min(b.get(base)?).clone()));
    a.iter().filter_map(both).collect()
}

/// Takes the powers `b` out of the powers `a`. What isn't in there is left over.
fn take_out(a: &mut Powers, b: Powers) -> Powers {
    let mut left = Powers::new();
    for (base, exponent) in b {
        let own = a.remove(&base).unwrap_or(Integer::ZERO);
        let rest = own - &exponent;
        if rest.is_negative() {
            left.insert(base, -rest);
        } else if !rest.is_zero() {
            a.insert(base, rest);
        }
    }
    left
}

fn add_power(powers: &mut Powers, base: Expr, exponent: &Integer) {
    *powers.entry(base).or_insert(Integer::ZERO) += exponent;
}

fn product_of(powers: &Powers, limits: &Limits) -> Result<Expr> {
    let powers = powers.iter().map(|(base, n)| base.power(&Expr::integer(n.clone()), limits));
    Expr::product(&powers.collect::<Result<Vec<_>>>()?, limits)
}

impl Term {
    fn new(e: &Expr, limits: &Limits) -> Result<Term> {
        limits.check()?;
        let (mut number, factors) = e.split_number();
        let (mut above, mut below) = (Powers::new(), Powers::new());
        for factor in factors {
            let (mut base, exponent) = with_whole_exponent(factor, limits)?;
            if base.is_sum() {
                let (content, rest) = base.primitive()?;
                number = &number * &content.power(small(&exponent)?)?;
                base = rest;
            }
            if exponent.is_negative() {
                add_power(&mut below, base, &-exponent);
            } else {
                add_power(&mut above, base, &exponent);
            }
        }
        Ok(Term { number, above, below })
    }

    fn gcd(&self, other: &Term) -> Result<Term> {
        Ok(Term {
            number: gcd_of_numbers(&self.number, &other.number)?,
            above: common(&self.above, &other.above),
            below: common(&self.below, &other.below),
        })
    }

    /// Divides by a term whose powers may go beyond those of this one.
    fn divided(mut self, by: &Term) -> Result<Term> {
        let more_below = take_out(&mut self.above, by.above.clone());
        let more_above = take_out(&mut self.below, by.below.clone());
        for (base, exponent) in more_below {
            add_power(&mut self.below, base, &exponent);
        }
        for (base, exponent) in more_above {
            add_power(&mut self.above, base, &exponent);
        }
        Ok(Term { number: self.number.divide(&by.number)?, ..self })
    }

    /// The product with other powers.
    fn times(&self, powers: Powers, limits: &Limits) -> Result<Expr> {
        let mut above = self.above.clone();
        for (base, exponent) in powers {
            add_power(&mut above, base, &exponent);
        }
        product_of(&above, limits)?.with_number_inside(&self.number)
    }
}

/// An exponent of a number, which is never large in practice.
fn small(n: &Integer) -> Result<i64> {
    let too_large = || sorrel_base::Error::unsupported(format!("the exponent {n} of a number"));
    n.to_i64().ok_or_else(too_large)
}

/// The powers that every denominator divides.
fn common_denominator(terms: &[Term]) -> Powers {
    let mut denominator = Powers::new();
    for (base, exponent) in terms.iter().flat_map(|term| &term.below) {
        let most = denominator.entry(base.clone()).or_insert(Integer::ZERO);
        *most = (*most).clone().max(exponent.clone());
    }
    denominator
}

/// The sum of these terms as one fraction, with everything in front that all of them have. Without
/// `is_fraction`, only that is done.
fn sum_as_product(parts: &[Expr], is_fraction: bool, limits: &Limits) -> Result<Expr> {
    let terms = parts.iter().filter(|part| !part.is_integer_value(0));
    let terms = terms.map(|part| Term::new(part, limits)).collect::<Result<Vec<_>>>()?;
    let Some(first) = terms.first() else { return Ok(Expr::integer(0)) };
    let common = terms.iter().skip(1).try_fold(first.clone(), |all, term| all.gcd(term))?;
    let terms = terms.into_iter().map(|term| term.divided(&common)).collect::<Result<Vec<_>>>()?;
    let denominator = if is_fraction { common_denominator(&terms) } else { Powers::new() };
    let above = terms.iter().map(|term| {
        let mut missing = denominator.clone();
        let below = take_out(&mut missing, term.below.clone());
        term.times(missing, limits)?.over(&product_of(&below, limits)?)
    });
    let (content, above) = Expr::sum(&above.collect::<Result<Vec<_>>>()?)?.primitive()?;
    let over = |powers: &Powers| product_of(powers, limits)?.power(&Expr::integer(-1), limits);
    let factors =
        [product_of(&common.above, limits)?, above, over(&denominator)?, over(&common.below)?];
    Expr::product(&factors, limits)?.with_number_in_front(&(&common.number * &content))
}

impl Expr {
    /// The number that all terms of a sum have in common, and the sum without it. Anything else stays as it
    /// is.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let (number, rest) = Expr::read("4*x + 6*y", &Limits::none())?.primitive()?;
    /// assert_eq!((number, rest.to_string()), (2.into(), "2*x + 3*y".to_string()));
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn primitive(&self) -> Result<(Fraction, Expr)> {
        let Kind::Sum(sum) = self.kind() else { return Ok((Fraction::ONE, self.clone())) };
        let mut content = sum.number.abs();
        for (_, factor) in &sum.terms {
            content = gcd_of_numbers(&content, factor)?;
        }
        let rest = self.with_number_inside(&content.inverse()?)?;
        Ok((content, rest))
    }

    /// The product with a number that stays in front of a sum. Only a minus goes into the sum.
    pub(crate) fn with_number_in_front(&self, number: &Fraction) -> Result<Expr> {
        if *number == -Fraction::ONE { self.negated() } else { self.with_number(number) }
    }

    /// Brings every sum in the expression to a common denominator, and puts in front what all of its terms
    /// have. Nothing is multiplied out.
    ///
    /// With `deep` that also happens in exponents and in the arguments of functions. Without `is_fraction`,
    /// only the common factors are taken out.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let limits = Limits::none();
    /// let f = Expr::read("1/x + 1/(x*y)", &limits)?;
    /// assert_eq!(f.together(false, true, &limits)?.to_string(), "(y + 1)/(x*y)");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn together(&self, deep: bool, is_fraction: bool, limits: &Limits) -> Result<Expr> {
        let inner = |part: &Expr| part.together(deep, is_fraction, limits);
        match self.kind() {
            Kind::Number(_) | Kind::Constant(_) | Kind::Symbol(_) => Ok(self.clone()),
            Kind::Sum(_) => {
                let terms = self.terms()?.iter().map(inner).collect::<Result<Vec<_>>>()?;
                sum_as_product(&terms, is_fraction, limits)
            }
            Kind::Product(_) => {
                let parts = self.parts()?.iter().map(inner).collect::<Result<Vec<_>>>()?;
                Expr::product(&parts, limits)
            }
            // A power of E is a function: exp.
            Kind::Power(base, exponent) if *base == Expr::constant(Constant::E) => {
                if deep {
                    base.power(&inner(exponent)?, limits)
                } else {
                    Ok(self.clone())
                }
            }
            Kind::Power(base, exponent) => {
                let exponent = if deep { inner(exponent)? } else { exponent.clone() };
                inner(base)?.power(&exponent, limits)
            }
            Kind::Function(name, arguments) if deep => {
                call(name, &arguments.iter().map(inner).collect::<Result<Vec<_>>>()?, limits)
            }
            Kind::Function(..) => Ok(self.clone()),
        }
    }
}
