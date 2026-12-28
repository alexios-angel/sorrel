//! Derivatives, and doing something with each part of an expression.

use crate::facts::Facts;
use crate::functions::{KNOWN, call};
use crate::node::{Constant, Expr, Kind, Product};
use crate::sum::Terms;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Fraction;
use std::collections::BTreeSet;

/// A symbol that is nowhere else. No text and no user can write a name that starts like this.
pub(crate) fn fresh_symbol(i: usize, facts: Facts) -> Expr {
    Expr::symbol_with(&format!("\0{i}"), facts)
}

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

    /// Whether there is a function in it that is known by its name only, as in `f(2)`.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let [known, unknown] = ["factorial(1/2)", "f(1/2)"].map(|text| Expr::read(text, &Limits::none()));
    /// assert!(!known?.has_unknown_function() && unknown?.has_unknown_function());
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn has_unknown_function(&self) -> bool {
        match self.kind() {
            Kind::Number(_) | Kind::Constant(_) | Kind::Symbol(_) => false,
            Kind::Sum(sum) => sum.terms.iter().any(|(term, _)| term.has_unknown_function()),
            Kind::Product(product) => product.factors.iter().any(Expr::has_unknown_function),
            Kind::Power(base, exponent) => {
                base.has_unknown_function() || exponent.has_unknown_function()
            }
            Kind::Function(name, arguments) => {
                !KNOWN.contains(&&**name) || arguments.iter().any(Expr::has_unknown_function)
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

    /// The same, where `x + 1` is also a part of `x + y + 1`, and `x*y` one of `x*y*z`.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let [f, part] = ["(x + y + 1)**2", "x + 1"].map(|text| Expr::read(text, &Limits::none()));
    /// assert!(f?.has(&part?)?);
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn has(&self, part: &Expr) -> Result<bool> {
        if self == part {
            return Ok(true);
        }
        let own = self.parts()?;
        let is_same_kind = match self.kind() {
            Kind::Sum(_) => part.is_sum(),
            Kind::Product(_) => matches!(part.kind(), Kind::Product(_)),
            _ => false,
        };
        if is_same_kind && part.parts()?.iter().all(|part| own.contains(part)) {
            return Ok(true);
        }
        for inner in &own {
            if inner.has(part)? {
                return Ok(true);
            }
        }
        Ok(false)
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

    /// Replaces parts by other expressions, all at the same time. Only a whole part counts: `x*y` is one in
    /// `x*y + z`, but not in `x*y*z`.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let limits = Limits::none();
    /// let [f, part] = ["x**2 + x**4", "x**2"].map(|text| Expr::read(text, &limits));
    /// let (part, y) = (part?, Expr::symbol("y"));
    /// let change = |e: &Expr| (*e == part).then(|| y.clone());
    /// assert_eq!(f?.replace_parts(&change, &limits)?.to_string(), "x**4 + y");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn replace_parts(
        &self,
        meaning: &dyn Fn(&Expr) -> Option<Expr>,
        limits: &Limits,
    ) -> Result<Expr> {
        if let Some(other) = meaning(self) {
            return Ok(other);
        }
        let mut change = |part: &Expr| part.replace_parts(meaning, limits);
        match self.kind() {
            // Here the number in a sum or in front of a product is a part as well.
            Kind::Sum(_) | Kind::Product(_) => {
                limits.check()?;
                let before = self.parts()?;
                let parts = before.iter().map(change).collect::<Result<Vec<_>>>()?;
                match self.is_sum() {
                    // Built again, 2*(x + 3) would become 2*x + 6.
                    _ if parts == before => Ok(self.clone()),
                    true => Expr::sum(&parts),
                    false => Expr::product(&parts, limits),
                }
            }
            _ => self.map_parts(limits, &mut change),
        }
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
