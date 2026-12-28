//! Products in their simple form: every base once, with its exponent.
//!
//! What is gathered, and in which order, follows `Mul.flatten` in SymPy's `core/mul.py` (Copyright 2006-2023
//! SymPy Development Team, BSD licence).

use crate::node::{Constant, Expr, Kind, Product};
use crate::roots::Roots;
use crate::sum::Terms;
use sorrel_base::{Limits, Result};
use sorrel_int::Fraction;
use std::cmp::Ordering;

/// The parts of a product that is being built. Bases may still come more than once.
struct Factors<'a> {
    number: Fraction,
    /// Roots of numbers. They mix with each other and with the number.
    roots: Roots,
    /// Numbers to a power that isn't a number, such as `2**x`.
    exponentials: Vec<(Expr, Expr)>,
    /// Everything else as base and exponent.
    powers: Vec<(Expr, Expr)>,
    limits: &'a Limits,
}

impl Factors<'_> {
    fn multiply(&mut self, factor: &Expr) -> Result<()> {
        match factor.kind() {
            Kind::Number(number) => self.number = self.number.multiply(number, self.limits)?,
            Kind::Product(product) => {
                self.number = self.number.multiply(&product.number, self.limits)?;
                for factor in &product.factors {
                    self.multiply(factor)?;
                }
            }
            Kind::Constant(Constant::I) => self.roots.multiply_by_i(),
            Kind::Power(base, exponent) => match (base.as_number(), exponent.as_number()) {
                (Some(base), Some(exponent)) => self.roots.multiply(base, exponent),
                (Some(_), None) => self.exponentials.push(factor.base_and_exponent()?),
                _ => self.powers.push((base.clone(), exponent.clone())),
            },
            _ => self.powers.push((factor.clone(), Expr::integer(1))),
        }
        Ok(())
    }

    /// Adds the exponents of equal bases. That may give a product or a number again, which is taken apart
    /// until nothing changes any more.
    fn gather(&mut self) -> Result<Vec<Expr>> {
        loop {
            let mut factors = Vec::with_capacity(self.powers.len());
            let mut changed = Vec::new();
            for (base, exponent) in add_exponents(std::mem::take(&mut self.powers))? {
                let power = base.power(&exponent, self.limits)?;
                let (new_base, _) = power.split_power();
                let is_plain = *new_base == base
                    && !matches!(
                        power.kind(),
                        Kind::Product(_) | Kind::Number(_) | Kind::Constant(Constant::I)
                    );
                if is_plain { factors.push(power) } else { changed.push(power) }
            }
            if changed.is_empty() {
                return Ok(factors);
            }
            for factor in factors.iter().chain(&changed) {
                self.multiply(factor)?;
            }
        }
    }

    /// `2**x * 3**x` is `6**x`.
    fn gather_exponentials(&mut self) -> Result<Vec<Expr>> {
        let mut groups: Vec<(Expr, Expr)> = Vec::new();
        for (base, exponent) in add_exponents(std::mem::take(&mut self.exponentials))? {
            match groups.iter_mut().find(|(_, other)| *other == exponent) {
                Some((product, _)) => *product = product.times(&base)?,
                None => groups.push((base, exponent)),
            }
        }
        groups.iter().map(|(base, exponent)| base.power(exponent, self.limits)).collect()
    }

    fn finish(mut self) -> Result<Expr> {
        let mut factors = self.gather()?;
        let exponentials = self.gather_exponentials()?;
        let (number, roots) = self.roots.finish(self.limits)?;
        let mut number = self.number.multiply(&number, self.limits)?;
        for factor in exponentials.into_iter().chain(roots) {
            let (more, parts) = factor.split_number();
            number = number.multiply(&more, self.limits)?;
            factors.extend_from_slice(parts);
        }
        if number.is_zero() {
            return Ok(Expr::integer(0));
        }
        factors.sort_unstable_by(by_base);
        if let [factor] = &factors[..] {
            return factor.with_number_inside(&number);
        }
        Expr::from_sorted_factors(number, factors)
    }
}

/// The order of the factors in a product: by the base, and for equal bases by the exponent.
fn by_base(a: &Expr, b: &Expr) -> Ordering {
    let [(base, exponent), (other_base, other_exponent)] = [a, b].map(Expr::split_power);
    base.cmp(other_base).then_with(|| exponent.cmp(&other_exponent))
}

/// Adds the exponents of equal bases if they differ only by a number: `x**2 * x**3`, but not `x**a * x**b`.
fn add_exponents(mut powers: Vec<(Expr, Expr)>) -> Result<Vec<(Expr, Expr)>> {
    let compare = |(base, exponent): &(Expr, Expr), (other_base, other_exponent): &(Expr, Expr)| {
        let rests = [exponent, other_exponent].map(|exponent| exponent.split_number().1);
        base.cmp(other_base).then_with(|| rests[0].cmp(rests[1]))
    };
    powers.sort_unstable_by(compare);
    let mut result: Vec<(Expr, Expr)> = Vec::with_capacity(powers.len());
    for power in powers {
        match result.last_mut() {
            Some(last) if compare(last, &power) == Ordering::Equal => {
                last.1 = last.1.plus(&power.1)?;
            }
            _ => result.push(power),
        }
    }
    result.retain(|(_, exponent)| !exponent.is_integer_value(0));
    Ok(result)
}

impl Expr {
    /// The product of any number of expressions.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let [x, y] = ["x", "y"].map(Expr::symbol);
    /// let product = Expr::product(&[x.clone(), y, x], &Limits::none())?;
    /// assert_eq!(product.to_string(), "x**2*y");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn product(parts: &[Expr], limits: &Limits) -> Result<Expr> {
        if let [a, b] = parts {
            if let Some(number) = a.as_number() {
                return b.times_number(number);
            }
            if let Some(number) = b.as_number() {
                return a.times_number(number);
            }
        }
        let mut factors = Factors {
            number: Fraction::ONE,
            roots: Roots::default(),
            exponentials: Vec::new(),
            powers: Vec::with_capacity(parts.len()),
            limits,
        };
        for part in parts {
            factors.multiply(part)?;
        }
        factors.finish()
    }

    /// The product of two expressions. A number times a sum is the sum of the products.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// let sum = Expr::symbol("x").plus(&Expr::integer(1))?;
    /// assert_eq!(Expr::integer(2).times(&sum)?.to_string(), "2*x + 2");
    /// assert_eq!(Expr::symbol("y").times(&sum)?.to_string(), "y*(x + 1)");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn times(&self, other: &Expr) -> Result<Expr> {
        Expr::product(&[self.clone(), other.clone()], &Limits::none())
    }

    /// The same expression with the opposite sign.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// assert_eq!(Expr::symbol("x").negated()?.to_string(), "-x");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn negated(&self) -> Result<Expr> {
        self.times_number(&-Fraction::ONE)
    }

    /// The quotient of two expressions.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// let x = Expr::symbol("x");
    /// assert_eq!(x.over(&Expr::integer(2))?.to_string(), "x/2");
    /// assert!(x.over(&Expr::integer(0)).is_err());
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn over(&self, other: &Expr) -> Result<Expr> {
        self.times(&other.power(&Expr::integer(-1), &Limits::none())?)
    }

    fn times_number(&self, number: &Fraction) -> Result<Expr> {
        let (own, rest) = self.split_number();
        if let [factor] = rest {
            // The number in 2*(x + 1) was kept outside on purpose, so it stays there.
            let total = &own * number;
            return if own == Fraction::ONE {
                factor.with_number_inside(&total)
            } else {
                factor.with_number(&total)
            };
        }
        self.with_number(number)
    }

    /// The product with a number, which goes into the terms if this is a sum.
    pub(crate) fn with_number_inside(&self, number: &Fraction) -> Result<Expr> {
        if self.is_sum() && !number.is_zero() {
            let mut terms = Terms::default();
            terms.add(self, number)?;
            return terms.finish();
        }
        self.with_number(number)
    }

    /// The product with a number, which stays in front of a sum: `2*(x + 1)`.
    pub(crate) fn with_number(&self, number: &Fraction) -> Result<Expr> {
        let (own, factors) = self.split_number();
        let number = &own * number;
        match factors {
            _ if number.is_zero() => Ok(Expr::integer(0)),
            [] => Ok(Expr::number(number)),
            [factor] if number == Fraction::ONE => Ok(factor.clone()),
            _ => Expr::from_sorted_factors(number, factors.to_vec()),
        }
    }

    fn from_sorted_factors(number: Fraction, mut factors: Vec<Expr>) -> Result<Expr> {
        if number == Fraction::ONE
            && factors.len() == 1
            && let Some(factor) = factors.pop()
        {
            return Ok(factor);
        }
        if factors.is_empty() {
            return Ok(Expr::number(number));
        }
        Expr::from_kind(Kind::Product(Product { number, factors }))
    }

    /// The product of factors that are in their simple form and in order already.
    pub(crate) fn from_factors(factors: Vec<Expr>) -> Result<Expr> {
        Expr::from_sorted_factors(Fraction::ONE, factors)
    }
}
