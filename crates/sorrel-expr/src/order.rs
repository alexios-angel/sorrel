//! The order in which terms and factors are printed, which is SymPy's.
//!
//! The keys are those of `sort_key`, `class_key` and `as_ordered_terms` in SymPy's `core/basic.py`,
//! `core/expr.py` and `core/numbers.py` (Copyright 2006-2023 SymPy Development Team, BSD licence).

use crate::node::{Constant, Expr, Kind};
use sorrel_base::Result;
use sorrel_int::{Fraction, Integer};
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

/// What decides the place of an expression among others. The fields are compared one after the other.
#[derive(PartialEq, Eq, PartialOrd, Ord, Clone)]
struct Key {
    /// Numbers come first, then symbols, products, sums, and functions at the end.
    class: (u8, u16, String),
    count: usize,
    parts: Rc<Vec<Part>>,
    /// Only a plain number has none.
    exponent: Option<Box<Key>>,
    number: Fraction,
}

#[derive(PartialEq, Eq, PartialOrd, Ord, Clone)]
enum Part {
    Text(String),
    Key(Key),
}

fn number_key(number: Fraction) -> Key {
    let class = (1, 0, "Number".into());
    Key { class, count: 0, parts: Rc::default(), exponent: None, number }
}

fn class_of(e: &Expr) -> (u8, u16, String) {
    match e.kind() {
        Kind::Number(_) => (1, 0, "Number".into()),
        Kind::Constant(Constant::E) => (2, 0, "Exp1".into()),
        Kind::Constant(Constant::I) => (2, 0, "ImaginaryUnit".into()),
        Kind::Constant(Constant::Pi) => (2, 0, "Pi".into()),
        Kind::Symbol(_) => (2, 0, "Symbol".into()),
        Kind::Product(_) => (3, 0, "Mul".into()),
        Kind::Sum(_) => (3, 1, "Add".into()),
        Kind::Power(..) => (3, 2, "Pow".into()),
        Kind::Function(name, _) => {
            let is_known = matches!(&**name, "Abs" | "binomial" | "factorial" | "fibonacci");
            (4, if is_known { 10_000 } else { 0 }, name.to_string())
        }
    }
}

/// Finds the order of parts, and remembers the keys of sums and products. The order of a sum needs the keys of
/// what is in it, and so does its own key. Without a memory, every pair of brackets would double the work.
#[derive(Default)]
pub(crate) struct Order {
    known: HashMap<Expr, Rc<Vec<Part>>>,
}

impl Order {
    fn key(&mut self, e: &Expr) -> Result<Key> {
        if let Some(number) = e.as_number() {
            return Ok(number_key(number.clone()));
        }
        let (number, rest) = e.number_and_rest()?;
        let (base, exponent) = rest.base_and_exponent()?;
        if base == Expr::constant(Constant::E) && !exponent.is_integer_value(1) {
            // A power of E has the place of the function exp.
            let (class, parts) = ((4, 10, "exp".into()), self.keys(&[exponent])?);
            let exponent = Some(Box::new(number_key(Fraction::ONE)));
            return Ok(Key { class, count: 1, parts, exponent, number });
        }
        let parts = self.parts(&base)?;
        let exponent = Some(Box::new(self.key(&exponent)?));
        Ok(Key { class: class_of(&base), count: parts.len(), parts, exponent, number })
    }

    fn parts(&mut self, base: &Expr) -> Result<Rc<Vec<Part>>> {
        if let Some(parts) = self.known.get(base) {
            return Ok(parts.clone());
        }
        let parts = match base.kind() {
            Kind::Number(_) | Kind::Constant(_) | Kind::Symbol(_) => {
                return Ok(Rc::new(vec![Part::Text(base.to_string())]));
            }
            Kind::Power(base, exponent) => return self.keys(&[base.clone(), exponent.clone()]),
            Kind::Function(_, arguments) => return self.keys(arguments),
            Kind::Sum(_) => self.terms(base)?,
            Kind::Product(_) => self.factors(base)?,
        };
        let parts = self.keys(&parts)?;
        self.known.insert(base.clone(), parts.clone());
        Ok(parts)
    }

    fn keys(&mut self, parts: &[Expr]) -> Result<Rc<Vec<Part>>> {
        parts.iter().map(|part| Ok(Part::Key(self.key(part)?))).collect::<Result<_>>().map(Rc::new)
    }

    fn sorted(&mut self, parts: Vec<Expr>) -> Result<Vec<Expr>> {
        let mut keyed = Vec::with_capacity(parts.len());
        for part in parts {
            keyed.push((self.key(&part)?, part));
        }
        keyed.sort_by(|(a, _), (b, _)| a.cmp(b));
        Ok(keyed.into_iter().map(|(_, part)| part).collect())
    }

    /// The factors of a product in the order in which they are printed, with the number first.
    pub(crate) fn factors(&mut self, e: &Expr) -> Result<Vec<Expr>> {
        let Kind::Product(product) = e.kind() else { return Ok(vec![e.clone()]) };
        let mut factors = self.sorted(product.factors.clone())?;
        if product.number != Fraction::ONE {
            factors.insert(0, Expr::number(product.number.clone()));
        }
        Ok(factors)
    }

    /// The terms of a sum in the order in which they are printed.
    pub(crate) fn terms(&mut self, e: &Expr) -> Result<Vec<Expr>> {
        let mut terms = e.terms()?;
        if let [a, b] = &terms[..] {
            if starts_with_number(&[a.clone(), b.clone()]) {
                terms.reverse();
                return Ok(terms);
            }
            if starts_with_number(&[b.clone(), a.clone()]) {
                return Ok(terms);
            }
        }
        let terms = terms.into_iter().map(take_apart).collect::<Result<Vec<_>>>()?;
        let mut bases: Vec<Expr> =
            terms.iter().flat_map(|term| &term.powers).map(|x| x.0.clone()).collect();
        bases.sort_unstable();
        bases.dedup();
        let places: BTreeMap<Expr, usize> = self.sorted(bases)?.into_iter().zip(0..).collect();
        let mut keyed = Vec::with_capacity(terms.len());
        for Term { term, number, powers } in terms {
            let with_places = powers.into_iter().map(|(base, exponent)| (places[&base], exponent));
            let mut powers: Vec<_> = with_places.collect();
            powers.sort_unstable();
            keyed.push((powers, number, term));
        }
        keyed.sort_by(|(a, x, _), (b, y, _)| {
            compare_exponents(a, b).then_with(|| compare_rough(*x, *y))
        });
        Ok(keyed.into_iter().map(|(_, _, term)| term).collect())
    }
}

/// Sorts expressions the way SymPy's `default_sort_key` does.
///
/// ```
/// use sorrel_expr::{Expr, sorted};
/// let [x, y] = ["x", "y"].map(Expr::symbol);
/// assert_eq!(sorted(vec![y.clone(), Expr::integer(3), x.clone()])?, [Expr::integer(3), x, y]);
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn sorted(parts: Vec<Expr>) -> Result<Vec<Expr>> {
    Order::default().sorted(parts)
}

/// A complex number that is only roughly right. It decides nothing but the order of printed terms.
type Rough = (f64, f64);

fn multiply_rough(a: Rough, b: Rough) -> Rough {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}

/// About how large a number is that may contain roots and constants, or nothing if there is a symbol in it.
fn rough(e: &Expr) -> Option<Rough> {
    match e.kind() {
        Kind::Number(number) => Some((number.to_f64(), 0.0)),
        Kind::Constant(Constant::E) => Some((std::f64::consts::E, 0.0)),
        Kind::Constant(Constant::I) => Some((0.0, 1.0)),
        Kind::Constant(Constant::Pi) => Some((std::f64::consts::PI, 0.0)),
        Kind::Symbol(_) | Kind::Function(..) => None,
        Kind::Sum(sum) => {
            sum.terms.iter().try_fold((sum.number.to_f64(), 0.0), |all, (term, x)| {
                let (real, imaginary) = rough(term)?;
                Some((all.0 + real * x.to_f64(), all.1 + imaginary * x.to_f64()))
            })
        }
        Kind::Product(product) => {
            product.factors.iter().try_fold((product.number.to_f64(), 0.0), |all, x| {
                Some(multiply_rough(all, rough(x)?))
            })
        }
        Kind::Power(base, exponent) => Some(rough_power(rough(base)?, rough(exponent)?)),
    }
}

fn rough_power((x, y): Rough, exponent: Rough) -> Rough {
    let (size, angle) = multiply_rough((x.hypot(y).ln(), y.atan2(x)), exponent);
    let (sin, cos) = angle.sin_cos();
    (size.exp() * cos, size.exp() * sin)
}

/// One term of a sum, as a number and powers of what the sum is made of.
struct Term {
    term: Expr,
    number: Rough,
    powers: Vec<(Expr, Integer)>,
}

/// Splits a factor into a base and a whole exponent: `sqrt(x)**3` is the third power of `sqrt(x)`.
fn base_and_count(factor: &Expr) -> Result<(Expr, Integer)> {
    let (base, exponent) = factor.split_power();
    let Some(exponent) = exponent else { return Ok((factor.clone(), Integer::ONE)) };
    let (number, rest) = exponent.number_and_rest()?;
    let below =
        Expr::number(Fraction::from_reduced_parts(Integer::ONE, number.denominator().clone()));
    if exponent.as_number().is_some() || number != Fraction::ONE {
        let exponent = rest.times(&below)?;
        let limits = sorrel_base::Limits::none();
        return Ok((base.power(&exponent, &limits)?, number.numerator().clone()));
    }
    Ok((factor.clone(), Integer::ONE))
}

fn take_apart(term: Expr) -> Result<Term> {
    let (number, factors) = term.split_number();
    let (mut number, mut powers) = ((number.to_f64(), 0.0), Vec::new());
    for factor in factors {
        match rough(factor) {
            Some(size) => number = multiply_rough(number, size),
            None => powers.push(base_and_count(factor)?),
        }
    }
    Ok(Term { number, powers, term })
}

/// Compares lists of exponents, in which a missing place is a zero. The larger exponent comes first.
fn compare_exponents(a: &[(usize, Integer)], b: &[(usize, Integer)]) -> Ordering {
    for (x, y) in a.iter().zip(b) {
        let order = match x.0.cmp(&y.0) {
            Ordering::Equal => y.1.cmp(&x.1),
            Ordering::Less => Integer::ZERO.cmp(&x.1),
            Ordering::Greater => y.1.cmp(&Integer::ZERO),
        };
        if order.is_ne() {
            return order;
        }
    }
    let rest = |list: &[(usize, Integer)], other: usize| {
        list.get(other).map_or(Ordering::Equal, |(_, exponent)| exponent.cmp(&Integer::ZERO))
    };
    rest(b, a.len()).then(rest(a, b.len()).reverse())
}

fn compare_rough(a: Rough, b: Rough) -> Ordering {
    let is_complex = |x: Rough| x.1 != 0.0;
    let order = is_complex(a).cmp(&is_complex(b));
    order.then(a.1.total_cmp(&b.1)).then(a.0.total_cmp(&b.0))
}

/// `1 - x` stays like this, although x comes before 1 in all other sums.
fn starts_with_number(terms: &[Expr]) -> bool {
    let [term, number] = terms else { return false };
    let is_positive = match number.kind() {
        Kind::Number(number) => !number.is_negative(),
        Kind::Constant(constant) => *constant != Constant::I,
        _ => false,
    };
    let (factor, rest) = term.split_number();
    is_positive && factor.is_negative() && rest.len() == 1
}

impl Expr {
    /// The factors in the order in which they are printed, with the number first.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let parts = [Expr::symbol("y"), Expr::integer(3), Expr::symbol("x")];
    /// let factors = Expr::product(&parts, &Limits::none())?.ordered_factors()?;
    /// assert_eq!(factors, [Expr::integer(3), Expr::symbol("x"), Expr::symbol("y")]);
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn ordered_factors(&self) -> Result<Vec<Expr>> {
        Order::default().factors(self)
    }

    /// The terms in the order in which they are printed: by the exponents, the largest first.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// let sum = Expr::integer(1).plus(&Expr::symbol("x"))?;
    /// assert_eq!(sum.ordered_terms()?, [Expr::symbol("x"), Expr::integer(1)]);
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn ordered_terms(&self) -> Result<Vec<Expr>> {
        Order::default().terms(self)
    }
}
