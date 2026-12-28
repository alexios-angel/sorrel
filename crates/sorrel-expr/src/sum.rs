//! Sums in their simple form: every term once, with its factor.

use crate::node::{Expr, Kind, Sum};
use sorrel_base::Result;
use sorrel_int::Fraction;

/// The parts of a sum that is being built. Terms may still come more than once.
#[derive(Default)]
pub(crate) struct Terms {
    number: Option<Fraction>,
    terms: Vec<(Expr, Fraction)>,
}

impl Terms {
    /// Adds an expression so many times.
    pub(crate) fn add(&mut self, term: &Expr, times: &Fraction) -> Result<()> {
        match term.kind() {
            Kind::Number(number) => self.add_number(&(number * times)),
            Kind::Sum(sum) => {
                self.add_number(&(&sum.number * times));
                let terms = sum.terms.iter().map(|(term, factor)| (term.clone(), factor * times));
                self.terms.extend(terms);
            }
            _ => {
                let (number, rest) = term.number_and_rest()?;
                self.terms.push((rest, &number * times));
            }
        }
        Ok(())
    }

    fn add_number(&mut self, number: &Fraction) {
        let number = self.number.take().map_or_else(|| number.clone(), |old| &old + number);
        self.number = Some(number);
    }

    /// The sum in its simple form.
    pub(crate) fn finish(mut self) -> Result<Expr> {
        self.terms.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
        self.terms.dedup_by(|(term, factor), (kept, total)| {
            let is_same = term == kept;
            if is_same {
                *total = &*total + factor;
            }
            is_same
        });
        self.terms.retain(|(_, factor)| !factor.is_zero());
        Expr::from_terms(self.number.unwrap_or(Fraction::ZERO), self.terms)
    }
}

impl Expr {
    /// A number plus terms that are in order. With fewer than two parts this is no sum.
    fn from_terms(number: Fraction, mut terms: Vec<(Expr, Fraction)>) -> Result<Expr> {
        if number.is_zero()
            && terms.len() == 1
            && let Some((term, factor)) = terms.pop()
        {
            return Expr::number(factor).times(&term);
        }
        if terms.is_empty() {
            return Ok(Expr::number(number));
        }
        Expr::from_kind(Kind::Sum(Sum { number, terms }))
    }

    /// The sum of any number of expressions.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// let [x, y] = ["x", "y"].map(Expr::symbol);
    /// assert_eq!(Expr::sum(&[x.clone(), y, x])?.to_string(), "2*x + y");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn sum(parts: &[Expr]) -> Result<Expr> {
        let mut terms = Terms::default();
        for part in parts {
            terms.add(part, &Fraction::ONE)?;
        }
        terms.finish()
    }

    /// The sum of two expressions.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// let x = Expr::symbol("x");
    /// assert_eq!(x.plus(&Expr::integer(1))?.to_string(), "x + 1");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn plus(&self, other: &Expr) -> Result<Expr> {
        Expr::sum(&[self.clone(), other.clone()])
    }

    /// The difference of two expressions.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// let x = Expr::symbol("x");
    /// assert_eq!(x.minus(&x)?, Expr::integer(0));
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn minus(&self, other: &Expr) -> Result<Expr> {
        let mut terms = Terms::default();
        terms.add(self, &Fraction::ONE)?;
        terms.add(other, &-Fraction::ONE)?;
        terms.finish()
    }

    /// Adds one more term. That is quick for a long sum that nobody else has.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// let mut sum = Expr::integer(0);
    /// for name in ["x", "y", "x"] {
    ///     sum.add_term(&Expr::symbol(name))?;
    /// }
    /// assert_eq!(sum.to_string(), "2*x + y");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn add_term(&mut self, term: &Expr) -> Result<()> {
        let is_long = matches!(self.kind(), Kind::Sum(sum) if sum.terms.len() > 2);
        if is_long && !matches!(term.kind(), Kind::Sum(_) | Kind::Number(_)) {
            let (number, rest) = term.number_and_rest()?;
            if let Some(done) = self.sum_in_place(&rest, |sum| sum.insert(&rest, &number)) {
                return done;
            }
        }
        *self = self.plus(term)?;
        Ok(())
    }

    /// Whether this is a sum.
    pub(crate) fn is_sum(&self) -> bool {
        matches!(self.kind(), Kind::Sum(_))
    }

    /// The parts of a sum with their factors in front, and the number last. Anything else is its own only
    /// part.
    pub(crate) fn terms(&self) -> Result<Vec<Expr>> {
        let Kind::Sum(sum) = self.kind() else { return Ok(vec![self.clone()]) };
        let mut terms = Vec::with_capacity(sum.terms.len() + 1);
        for (term, factor) in &sum.terms {
            terms.push(term.with_number(factor)?);
        }
        if !sum.number.is_zero() {
            terms.push(Expr::number(sum.number.clone()));
        }
        Ok(terms)
    }
}

impl Sum {
    fn insert(&mut self, term: &Expr, factor: &Fraction) {
        match self.terms.binary_search_by(|(other, _)| other.cmp(term)) {
            Err(place) => self.terms.insert(place, (term.clone(), factor.clone())),
            Ok(place) => {
                let total = &self.terms[place].1 + factor;
                if total.is_zero() {
                    self.terms.remove(place);
                } else {
                    self.terms[place].1 = total;
                }
            }
        }
    }
}
