//! Puts terms together that have the same power of something.
//!
//! What counts as the same power follows `collect` in SymPy's `simplify/radsimp.py` (Copyright 2006-2023
//! SymPy Development Team, BSD licence). The function is written anew in Rust, without derivatives and
//! patterns.

use crate::change::fresh_symbol;
use crate::expand::Hints;
use crate::node::{Constant, Expr, Kind};
use crate::order::sorted;
use sorrel_base::{Limits, Result};
use sorrel_int::Fraction;
use std::collections::HashMap;

/// A function that makes another expression of one.
pub type Change<'f> = &'f dyn Fn(&Expr) -> Result<Expr>;

/// How to collect.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_expr::{Collect, Expr};
/// let limits = Limits::none();
/// let f = Expr::read("a*x**2 + b*x**2 + x", &limits)?;
/// let collect = Collect { exact: true, ..Collect::default() };
/// let [x, square] = ["x", "x**2"].map(|text| Expr::read(text, &limits));
/// assert_eq!(collect.apply(&f, &[square?], &limits)?.to_string(), "x**2*(a + b) + x");
/// assert_eq!(collect.apply(&f, &[x?], &limits)?.to_string(), "a*x**2 + b*x**2 + x");
/// # Ok::<(), sorrel_base::Error>(())
/// ```
#[derive(Default)]
pub struct Collect<'f> {
    /// Look for exactly these powers. Otherwise every power of the same base counts.
    pub exact: bool,
    /// What to do with everything that stands in front of a power.
    pub change: Option<Change<'f>>,
}

/// A factor as a base with a number and maybe something else as its exponent.
#[derive(PartialEq, Clone)]
struct Factor {
    base: Expr,
    number: Fraction,
    rest: Option<Expr>,
}

impl Factor {
    fn new(e: &Expr, limits: &Limits) -> Result<Factor> {
        let whole = Factor { base: e.clone(), number: Fraction::ONE, rest: None };
        let Kind::Power(base, exponent) = e.kind() else { return Ok(whole) };
        let (number, rest) = exponent.number_and_rest()?;
        if exponent.as_number().is_some() {
            return Ok(Factor { base: base.clone(), number, rest: None });
        }
        if *base != Expr::constant(Constant::E) {
            return Ok(Factor { base: base.clone(), number, rest: Some(rest) });
        }
        // exp(2*x) is the square of exp(x).
        Ok(match exponent.kind() {
            Kind::Product(_) => Factor { base: base.power(&rest, limits)?, number, rest: None },
            _ => whole,
        })
    }

    fn power(&self, limits: &Limits) -> Result<Expr> {
        let number = Expr::number(self.number.clone());
        let exponent = self.rest.as_ref().map_or(Ok(number.clone()), |rest| number.times(rest))?;
        self.base.power(&exponent, limits)
    }
}

fn product_of(factors: &[Factor], limits: &Limits) -> Result<Expr> {
    let factors = factors.iter().map(|factor| factor.power(limits)).collect::<Result<Vec<_>>>()?;
    expand_bases(&Expr::product(&factors, limits)?, limits)
}

fn factors_of(term: &Expr, limits: &Limits) -> Result<Vec<Factor>> {
    term.ordered_factors()?.iter().map(|factor| Factor::new(factor, limits)).collect()
}

/// What stands in front of each power, in the order in which the powers were found.
#[derive(Default)]
struct Table {
    powers: Vec<Expr>,
    terms: HashMap<Expr, Vec<Expr>>,
}

impl Table {
    fn add(&mut self, power: Expr, rest: Expr) {
        let terms = self.terms.entry(power.clone()).or_default();
        if terms.is_empty() {
            self.powers.push(power);
        }
        terms.push(rest);
    }

    fn rows(mut self) -> Result<Vec<(Expr, Expr)>> {
        let mut rest = |power: &Expr| Expr::sum(&self.terms.remove(power).unwrap_or_default());
        self.powers.into_iter().map(|power| Ok((power.clone(), rest(&power)?))).collect()
    }
}

/// `(2*x)**y` as `2**y*x**y`, on the outside only.
fn expand_bases(e: &Expr, limits: &Limits) -> Result<Expr> {
    let nothing =
        Hints { mul: false, multinomial: false, power_exp: false, deep: false, ..Hints::default() };
    e.expand_with(&nothing, limits)
}

fn is_symbol(e: &Expr) -> bool {
    matches!(e.kind(), Kind::Symbol(_))
}

/// Takes the factors that are looked for out of the others. The answer is nothing if one isn't there.
fn take_out(factors: &mut Vec<Factor>, wanted: &[Factor], exact: bool) -> Option<Vec<Factor>> {
    if factors.len() < wanted.len() {
        return None;
    }
    let (mut rest, mut found) = (factors.clone(), Vec::new());
    for one in wanted {
        if one.base.as_number().is_some() && one.number == Fraction::ONE && one.rest.is_none() {
            // A number is a part of everything.
            continue;
        }
        let is_same = |factor: &Factor| {
            factor.base == one.base
                && factor.rest == one.rest
                && (!exact || factor.number == one.number)
        };
        found.push(rest.remove(rest.iter().position(is_same)?));
    }
    *factors = rest;
    Some(found)
}

impl Collect<'_> {
    /// Puts together the terms with the same power of one of these parts. What is in brackets is treated
    /// the same way.
    pub fn apply(&self, f: &Expr, parts: &[Expr], limits: &Limits) -> Result<Expr> {
        self.with_symbols(f, parts, limits, &|f, parts| self.inside(f, parts, limits))
    }

    /// The powers, and what stands in front of each. Terms with none of them belong to 1, at the end.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Collect, Expr};
    /// let limits = Limits::none();
    /// let f = Expr::read("a*x + b*x + c", &limits)?;
    /// let table = Collect::default().table(&f, &[Expr::symbol("x")], &limits)?;
    /// let text: Vec<_> = table.iter().map(|(power, rest)| format!("{power}: {rest}")).collect();
    /// assert_eq!(text, ["x: a + b", "1: c"]);
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn table(&self, f: &Expr, parts: &[Expr], limits: &Limits) -> Result<Vec<(Expr, Expr)>> {
        let (symbols, back) = self.symbols_for(parts)?;
        let table = self.collected(&put_in(f, &back, limits)?, &symbols, limits)?;
        let restore = |e: &Expr| e.replace_parts(&|part| back.get(part).cloned(), limits);
        table.iter().map(|(power, rest)| Ok((restore(power)?, restore(rest)?))).collect()
    }

    /// New symbols for all parts that aren't symbols, and what they stand for.
    fn symbols_for(&self, parts: &[Expr]) -> Result<(Vec<Expr>, HashMap<Expr, Expr>)> {
        let (mut symbols, mut back) = (Vec::new(), HashMap::new());
        for (i, part) in parts.iter().enumerate() {
            if is_symbol(part) || is_symbol(&part.negated()?) {
                symbols.push(part.clone());
            } else {
                let symbol = fresh_symbol(i, part.facts());
                symbols.push(symbol.clone());
                back.insert(symbol, part.clone());
            }
        }
        Ok((symbols, back))
    }

    fn with_symbols(
        &self,
        f: &Expr,
        parts: &[Expr],
        limits: &Limits,
        work: &dyn Fn(&Expr, &[Expr]) -> Result<Expr>,
    ) -> Result<Expr> {
        let (symbols, back) = self.symbols_for(parts)?;
        if back.is_empty() {
            return work(f, parts);
        }
        let result = work(&put_in(f, &back, limits)?, &symbols)?;
        result.replace_parts(&|part| back.get(part).cloned(), limits)
    }

    /// First in the parts, and then in the sum itself.
    fn inside(&self, f: &Expr, symbols: &[Expr], limits: &Limits) -> Result<Expr> {
        limits.check()?;
        let inner = |part: &Expr| self.inside(part, symbols, limits);
        let f = match f.kind() {
            Kind::Product(_) => {
                let parts = f.parts()?.iter().map(inner).collect::<Result<Vec<_>>>()?;
                return Expr::product(&parts, limits);
            }
            Kind::Power(base, _) if *base == Expr::constant(Constant::E) => f.clone(),
            Kind::Power(base, exponent) => return inner(base)?.power(exponent, limits),
            Kind::Sum(_) => Expr::sum(&f.terms()?.iter().map(inner).collect::<Result<Vec<_>>>()?)?,
            _ => f.clone(),
        };
        let table = self.collected(&f, symbols, limits)?;
        let terms = table.iter().map(|(power, rest)| power.times(rest));
        Expr::sum(&terms.collect::<Result<Vec<_>>>()?)
    }

    fn collected(&self, f: &Expr, symbols: &[Expr], limits: &Limits) -> Result<Vec<(Expr, Expr)>> {
        let mut wanted = Vec::with_capacity(symbols.len());
        for symbol in symbols {
            wanted.push(factors_of(&expand_bases(symbol, limits)?, limits)?);
        }
        let (mut table, mut others) = (Table::default(), Vec::new());
        for term in f.terms()? {
            limits.check()?;
            let term = expand_bases(&term, limits)?;
            let mut rest = factors_of(&term, limits)?;
            match wanted.iter().find_map(|one| take_out(&mut rest, one, self.exact)) {
                Some(found) => {
                    table.add(product_of(&found, limits)?, product_of(&rest, limits)?);
                }
                None => others.push(term),
            }
        }
        let mut rows = table.rows()?;
        let others = Expr::sum(&others)?;
        if !others.is_integer_value(0) {
            rows.push((Expr::integer(1), others));
        }
        let Some(change) = self.change else { return Ok(rows) };
        rows.into_iter().map(|(power, rest)| Ok((power, change(&rest)?))).collect()
    }

    /// Also collects what stands next to one of the parts, such as `x*y` for the parts `x` and `y`. Whether
    /// the powers have to be exact is found out from the terms.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Collect, Expr};
    /// let limits = Limits::none();
    /// let f = Expr::read("a*x*y + b*x*y + x", &limits)?;
    /// let parts = ["x", "y"].map(Expr::symbol);
    /// let found = Collect::default().with_products(&f, &parts, &limits)?;
    /// assert_eq!(found.to_string(), "x*y*(a + b) + x");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn with_products(&self, f: &Expr, parts: &[Expr], limits: &Limits) -> Result<Expr> {
        let mut more = Vec::new();
        for term in f.terms()? {
            let has_part = parts.iter().any(|part| term.contains(part));
            if !has_part || parts.contains(&term) {
                continue;
            }
            let factors = term.ordered_factors()?;
            let found: Vec<Expr> = factors
                .into_iter()
                .filter(|factor| parts.iter().any(|part| factor.contains(part)))
                .collect();
            let product = Expr::product(&found, limits)?;
            if !parts.contains(&product) && !more.contains(&product) {
                more.push(product);
            }
        }
        let is_power = |e: &Expr| matches!(e.kind(), Kind::Power(base, _) if parts.contains(base));
        let exact = more.iter().all(is_power);
        let all = [parts, &sorted(more)?].concat();
        Collect { exact, change: self.change }.apply(f, &all, limits)
    }
}

/// The expression with new symbols in the place of what they stand for.
fn put_in(f: &Expr, back: &HashMap<Expr, Expr>, limits: &Limits) -> Result<Expr> {
    let mut pairs: Vec<(Expr, Expr)> =
        back.iter().map(|(symbol, part)| (part.clone(), symbol.clone())).collect();
    // The larger ones first, as in SymPy.
    pairs.sort_by_key(|(part, symbol)| (u32::MAX - part.size(), symbol.to_string()));
    f.substitute_all(&pairs, false, limits)
}
