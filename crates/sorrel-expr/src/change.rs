//! Derivatives, and doing something with each part of an expression.

use crate::functions::call;
use crate::node::{Constant, Expr, Kind, Product};
use crate::sum::Terms;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Fraction;
use std::collections::BTreeSet;

impl Expr {
    /// The same expression with every direct part replaced by something else.
    pub(crate) fn map_parts(
        &self,
        limits: &Limits,
        change: &mut dyn FnMut(&Expr) -> Result<Expr>,
    ) -> Result<Expr> {
        limits.check()?;
        match self.kind() {
            Kind::Number(_) | Kind::Constant(_) | Kind::Symbol(_) => Ok(self.clone()),
            Kind::Sum(sum) => {
                let mut terms = Terms::default();
                terms.add(&Expr::number(sum.number.clone()), &Fraction::ONE)?;
                for (term, factor) in &sum.terms {
                    terms.add(&change(term)?, factor)?;
                }
                terms.finish()
            }
            Kind::Product(product) => {
                let factors = product.factors.iter().map(change).collect::<Result<Vec<_>>>()?;
                if factors == product.factors {
                    return Ok(self.clone());
                }
                Expr::product(&factors, limits)?.times(&Expr::number(product.number.clone()))
            }
            Kind::Power(base, exponent) => change(base)?.power(&change(exponent)?, limits),
            Kind::Function(name, arguments) => {
                call(name, &arguments.iter().map(change).collect::<Result<Vec<_>>>()?, limits)
            }
        }
    }

    /// Like `map_parts`, but each term of a sum comes together with its number.
    pub(crate) fn map_terms(
        &self,
        limits: &Limits,
        change: &mut dyn FnMut(&Expr) -> Result<Expr>,
    ) -> Result<Expr> {
        if !self.is_sum() {
            return self.map_parts(limits, change);
        }
        limits.check()?;
        Expr::sum(&self.terms()?.iter().map(change).collect::<Result<Vec<_>>>()?)
    }

    /// All symbols in the expression, in no special order.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// let [x, y] = ["x", "y"].map(Expr::symbol);
    /// assert_eq!(x.plus(&y)?.minus(&x)?.symbols(), [y].into());
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn symbols(&self) -> BTreeSet<Expr> {
        let mut found = BTreeSet::new();
        self.collect_symbols(&mut found);
        found
    }

    fn collect_symbols(&self, found: &mut BTreeSet<Expr>) {
        match self.kind() {
            Kind::Symbol(_) => {
                found.insert(self.clone());
            }
            Kind::Number(_) | Kind::Constant(_) => {}
            Kind::Sum(sum) => sum.terms.iter().for_each(|(term, _)| term.collect_symbols(found)),
            Kind::Product(product) => {
                product.factors.iter().for_each(|factor| factor.collect_symbols(found));
            }
            Kind::Power(base, exponent) => {
                base.collect_symbols(found);
                exponent.collect_symbols(found);
            }
            Kind::Function(_, arguments) => {
                arguments.iter().for_each(|argument| argument.collect_symbols(found));
            }
        }
    }

    /// Whether a part of this expression, or all of it, is that expression.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// let [x, y] = ["x", "y"].map(Expr::symbol);
    /// assert!(x.plus(&y)?.contains(&y));
    /// assert!(!x.contains(&y));
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn contains(&self, part: &Expr) -> bool {
        self == part
            || match self.kind() {
                Kind::Number(_) | Kind::Constant(_) | Kind::Symbol(_) => false,
                Kind::Sum(sum) => sum.terms.iter().any(|(term, _)| term.contains(part)),
                Kind::Product(product) => product.factors.iter().any(|x| x.contains(part)),
                Kind::Power(base, exponent) => base.contains(part) || exponent.contains(part),
                Kind::Function(_, arguments) => arguments.iter().any(|x| x.contains(part)),
            }
    }

    /// The derivative with respect to a symbol.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let limits = Limits::none();
    /// let f = Expr::read("(x**2 + 1)**3 + x*y", &limits)?;
    /// assert_eq!(f.derivative(&Expr::symbol("x"), &limits)?.to_string(), "6*x*(x**2 + 1)**2 + y");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn derivative(&self, x: &Expr, limits: &Limits) -> Result<Expr> {
        limits.check()?;
        match self.kind() {
            _ if self == x => Ok(Expr::integer(1)),
            Kind::Number(_) | Kind::Constant(_) | Kind::Symbol(_) => Ok(Expr::integer(0)),
            Kind::Sum(sum) => {
                let mut terms = Terms::default();
                for (term, factor) in &sum.terms {
                    terms.add(&term.derivative(x, limits)?, factor)?;
                }
                terms.finish()
            }
            Kind::Product(product) => product.derivative(x, limits),
            Kind::Power(base, exponent) => self.derivative_of_power(base, exponent, x, limits),
            Kind::Function(name, _) if self.contains(x) => {
                Err(Error::unsupported(format!("the derivative of the function {name}")))
            }
            Kind::Function(..) => Ok(Expr::integer(0)),
        }
    }

    /// `(b**e)' = b**e * (e'*log(b) + b'*e/b)`.
    fn derivative_of_power(
        &self,
        base: &Expr,
        exponent: &Expr,
        x: &Expr,
        limits: &Limits,
    ) -> Result<Expr> {
        let (inner, outer) = (base.derivative(x, limits)?, exponent.derivative(x, limits)?);
        if *base == Expr::constant(Constant::E) {
            return Expr::product(&[self.clone(), outer], limits);
        }
        if !outer.is_integer_value(0) {
            return Err(Error::unsupported(format!(
                "logarithms, which the derivative of {self} contains"
            )));
        }
        if inner.is_integer_value(0) {
            return Ok(inner);
        }
        let factor = Expr::product(&[inner, exponent.clone()], limits)?.over(base)?;
        Expr::product(&[self.clone(), factor], limits)
    }

    /// Replaces several symbols by other expressions, all at the same time.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let [x, y] = ["x", "y"].map(Expr::symbol);
    /// let swap = |symbol: &Expr| if *symbol == x { Some(y.clone()) } else { Some(x.clone()) };
    /// assert_eq!(x.over(&y)?.replace_symbols(&swap, &Limits::none())?, y.over(&x)?);
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn replace_symbols(
        &self,
        meaning: &dyn Fn(&Expr) -> Option<Expr>,
        limits: &Limits,
    ) -> Result<Expr> {
        if let Kind::Symbol(_) = self.kind() {
            return Ok(meaning(self).unwrap_or_else(|| self.clone()));
        }
        self.map_parts(limits, &mut |part| part.replace_symbols(meaning, limits))
    }
}

impl Product {
    /// `(a*b*c)' = a'*b*c + a*b'*c + a*b*c'`.
    fn derivative(&self, x: &Expr, limits: &Limits) -> Result<Expr> {
        let mut terms = Terms::default();
        for (place, factor) in self.factors.iter().enumerate() {
            let inner = factor.derivative(x, limits)?;
            if inner.is_integer_value(0) {
                continue;
            }
            let others = [&self.factors[..place], &self.factors[place + 1..]].concat();
            let term = match inner.as_number() {
                // The other factors are in their simple form already.
                Some(number) => Expr::from_factors(others)?.with_number_inside(number)?,
                None => Expr::product(&[&others[..], &[inner]].concat(), limits)?,
            };
            terms.add(&term, &self.number)?;
        }
        terms.finish()
    }
}
