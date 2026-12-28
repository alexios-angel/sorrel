//! Multiplies out.
//!
//! Which steps there are, and in which order they run, follows `Expr.expand` in SymPy's `core/expr.py` and
//! the `_eval_expand_...` methods of its sums, products and powers (Copyright 2006-2023 SymPy Development
//! Team, BSD licence).

use crate::node::{Expr, Kind};
use crate::polynomials::expand_polynomial;
use crate::power::root_of_product;
use crate::sum::Terms;
use sorrel_base::{Limits, Result};
use sorrel_int::{Fraction, Integer};

/// What `expand` may do.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_expr::{Expr, Hints};
/// let limits = Limits::none();
/// let f = Expr::read("(x + 1)**2*(x + y)", &limits)?;
/// let hints = Hints { multinomial: false, ..Hints::default() };
/// assert_eq!(f.expand_with(&hints, &limits)?.to_string(), "x*(x + 1)**2 + y*(x + 1)**2");
/// # Ok::<(), sorrel_base::Error>(())
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Hints {
    /// `x*(y + z)` becomes `x*y + x*z`.
    pub mul: bool,
    /// `(x + y)**2` becomes `x**2 + 2*x*y + y**2`.
    pub multinomial: bool,
    /// `(2*x)**y` becomes `2**y*x**y`.
    pub power_base: bool,
    /// `2**(x + y)` becomes `2**x*2**y`.
    pub power_exp: bool,
    /// Take powers apart even where that isn't right for all numbers.
    pub force: bool,
    /// Go into the parts of the expression too.
    pub deep: bool,
}

impl Default for Hints {
    fn default() -> Hints {
        Hints {
            mul: true,
            multinomial: true,
            power_base: true,
            power_exp: true,
            force: false,
            deep: true,
        }
    }
}

type Step = fn(&Expr, &Hints, &Limits) -> Result<Expr>;

impl Expr {
    /// The same sum with the numbers in front of its terms reduced modulo n.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let f = Expr::read("9*x**2 + 6*x + 5", &Limits::none())?;
    /// assert_eq!(f.reduce(&5.into())?.to_string(), "4*x**2 + x");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn reduce(&self, n: &Integer) -> Result<Expr> {
        let mut terms = Terms::default();
        for term in self.terms()? {
            let (number, rest) = term.number_and_rest()?;
            let times = number.divide(&Fraction::from(n.clone()))?.floor();
            terms.add(&rest, &(&number - &Fraction::from(&times * n)))?;
        }
        terms.finish()
    }

    /// Multiplies everything out.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let limits = Limits::none();
    /// let f = Expr::read("(x + 1)**2*(x - 1)", &limits)?;
    /// assert_eq!(f.expand(&limits)?.to_string(), "x**3 + x**2 - x - 1");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn expand(&self, limits: &Limits) -> Result<Expr> {
        self.expand_with(&Hints::default(), limits)
    }

    /// The same, but only what the hints allow.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Expr, Hints};
    /// let limits = Limits::none();
    /// let f = Expr::read("(x*y)**a", &limits)?;
    /// assert_eq!(f.expand(&limits)?, f);
    /// let hints = Hints { force: true, ..Hints::default() };
    /// assert_eq!(f.expand_with(&hints, &limits)?.to_string(), "x**a*y**a");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn expand_with(&self, hints: &Hints, limits: &Limits) -> Result<Expr> {
        let steps: [(bool, Step); 4] = [
            (hints.multinomial, multiply_out_power),
            (hints.mul, multiply_out),
            (hints.power_base, split_base),
            (hints.power_exp, split_exponent),
        ];
        if hints.mul && hints.multinomial && hints.deep {
            // Polynomials multiply far faster than expressions, and there is only one way to write the answer.
            if let Some(result) = expand_polynomial(self, limits)? {
                return Ok(result);
            }
        }
        let mut result = self.clone();
        for (_, step) in steps.iter().filter(|(is_wanted, _)| *is_wanted) {
            result = everywhere(&result, *step, hints, limits)?;
        }
        loop {
            let before = result.clone();
            for (_, step) in steps[..2].iter().filter(|(is_wanted, _)| *is_wanted) {
                result = everywhere(&result, *step, hints, limits)?;
            }
            if result == before {
                return Ok(result);
            }
        }
    }
}

/// Applies a step to all parts first, and then to the whole.
fn everywhere(e: &Expr, step: Step, hints: &Hints, limits: &Limits) -> Result<Expr> {
    if !hints.deep {
        return step(e, hints, limits);
    }
    // The number of a term may belong into its denominator.
    let parts = e.map_terms(limits, &mut |part| everywhere(part, step, hints, limits))?;
    step(&parts, hints, limits)
}

/// The product of two sums, term by term.
fn multiply_sums(a: &Expr, b: &Expr, limits: &Limits) -> Result<Expr> {
    let mut terms = Terms::default();
    let others = b.terms()?;
    for term in a.terms()? {
        limits.check()?;
        for other in &others {
            terms.add(&Expr::product(&[term.clone(), other.clone()], limits)?, &Fraction::ONE)?;
        }
    }
    terms.finish()
}

/// `x*(y + z)` becomes `x*y + x*z`, above and below the fraction line.
fn multiply_out(e: &Expr, _: &Hints, limits: &Limits) -> Result<Expr> {
    if !matches!(e.kind(), Kind::Product(_)) {
        return Ok(e.clone());
    }
    let (above, below) = e.fraction(limits)?;
    if below.as_number().is_some() {
        return multiply_out_factors(e, limits);
    }
    let [above, below] = [above, below].map(|part| multiply_out_factors(&part, limits));
    let quotient = Expr::product(&[above?, below?.power(&Expr::integer(-1), limits)?], limits)?;
    multiply_out_factors(&quotient, limits)
}

fn multiply_out_factors(e: &Expr, limits: &Limits) -> Result<Expr> {
    let (number, factors) = e.split_number();
    let (sums, plain): (Vec<Expr>, Vec<Expr>) = factors.iter().cloned().partition(Expr::is_sum);
    let Some((first, others)) = sums.split_first() else { return Ok(e.clone()) };
    let mut product = first.clone();
    for sum in others {
        product = multiply_sums(&product, sum, limits)?;
    }
    let plain = Expr::from_factors(plain)?.with_number(&number)?;
    let mut terms = Terms::default();
    for term in product.terms()? {
        let term = Expr::product(&[plain.clone(), term], limits)?;
        // A product with the inverse of a sum can bring that sum up again.
        let term = if term.is_sum() { term } else { multiply_out_factors(&term, limits)? };
        terms.add(&term, &Fraction::ONE)?;
    }
    terms.finish()
}

/// `(x + y)**2` becomes `x**2 + 2*x*y + y**2`.
fn multiply_out_power(e: &Expr, hints: &Hints, limits: &Limits) -> Result<Expr> {
    let Kind::Power(base, exponent) = e.kind() else { return Ok(e.clone()) };
    let Some(number) = exponent.as_number() else {
        let is_number = base.as_number().is_some();
        return if is_number { split_exponent(e, hints, limits) } else { Ok(e.clone()) };
    };
    if !base.is_sum() {
        return Ok(e.clone());
    }
    let whole = number.abs().floor();
    let Some(count) = whole.to_u64().filter(|count| *count > 0) else { return Ok(e.clone()) };
    if number.is_negative() {
        let power = base.power(&Expr::number(number.abs()), limits)?;
        let power = multiply_out_power(&power, hints, limits)?;
        return power.power(&Expr::integer(-1), limits);
    }
    let power = power_of_sum(base, count, limits)?;
    let rest = number - &Fraction::from(whole);
    if rest.is_zero() {
        return Ok(power);
    }
    multiply_sums(&power, &base.power(&Expr::number(rest), limits)?, limits)
}

/// A power of a sum by repeated squaring.
fn power_of_sum(base: &Expr, exponent: u64, limits: &Limits) -> Result<Expr> {
    let mut power = base.clone();
    for place in (0..63 - exponent.leading_zeros()).rev() {
        power = multiply_sums(&power, &power, limits)?;
        if exponent >> place & 1 == 1 {
            power = multiply_sums(&power, base, limits)?;
        }
    }
    Ok(power)
}

/// `(2*x)**y` becomes `2**y*x**y`.
fn split_base(e: &Expr, hints: &Hints, limits: &Limits) -> Result<Expr> {
    let Kind::Power(base, exponent) = e.kind() else { return Ok(e.clone()) };
    let Kind::Product(product) = base.kind() else { return Ok(e.clone()) };
    if !hints.force && !exponent.is_known("integer") {
        return root_of_product(product, exponent, limits);
    }
    let mut powers = vec![Expr::number(product.number.clone()).power(exponent, limits)?];
    for factor in &product.factors {
        powers.push(factor.power(exponent, limits)?);
    }
    Expr::product(&powers, limits)
}

/// `2**(x + y)` becomes `2**x*2**y`. If the base can be zero, both exponents have to have the same sign.
fn split_exponent(e: &Expr, hints: &Hints, limits: &Limits) -> Result<Expr> {
    let Kind::Power(base, exponent) = e.kind() else { return Ok(e.clone()) };
    if !exponent.is_sum() {
        return Ok(e.clone());
    }
    let terms = exponent.terms()?;
    let all = |name| terms.iter().all(|term| term.is_known(name));
    let is_right =
        base.facts().is("zero") == Some(false) || all("nonnegative") || all("nonpositive");
    if !hints.force && !is_right {
        return Ok(e.clone());
    }
    let powers = terms.iter().map(|term| base.power(term, limits));
    Expr::product(&powers.collect::<Result<Vec<_>>>()?, limits)
}
