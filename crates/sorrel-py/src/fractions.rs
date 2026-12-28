//! Continued fractions and Egyptian fractions, with the names that SymPy gives them.

use crate::congruences::{whole_arguments, write_integers, write_rational};
use crate::errors::Failure;
use crate::expression::PyExpr;
use crate::numbers::write_integer;
use crate::primes::{fraction_parts, integer_argument};
use crate::work::{read_limits, run};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyIterator, PyList, PyTuple};
use sorrel_base::{Error, Limits, Result};
use sorrel_expr::{Expr, Kind};
use sorrel_int::{Fraction, Integer};
use sorrel_prime::Egyptian;

/// The number (p + sqrt(d)) / q.
struct Quadratic {
    p: Integer,
    q: Integer,
    d: Integer,
}

impl Quadratic {
    /// (p + s sqrt(d)) / q. A root that is taken s times is the root of s squared times d, and a
    /// negative s turns the fraction around instead.
    fn new(p: Integer, q: Integer, d: &Integer, s: &Integer) -> Quadratic {
        let (p, q) = if s.is_negative() { (-p, -q) } else { (p, q) };
        Quadratic { p, q, d: d * s * s }
    }

    /// A formula such as 1/2 + 3*sqrt(5)/4, or nothing if it is no such number.
    fn of_formula(x: &Expr, limits: &Limits) -> Result<Option<Quadratic>> {
        let Some((whole, (times, d))) = whole_and_root(x, limits)? else { return Ok(None) };
        // a/b + c/e sqrt(d) is (a e + b c sqrt(d)) / (b e).
        let p = whole.numerator() * times.denominator();
        let q = whole.denominator() * times.denominator();
        let s = whole.denominator() * times.numerator();
        Ok(Some(Quadratic::new(p, q, &d, &s)))
    }

    /// The same for a number or a formula, or a refusal by the name of `what` is wanted of it.
    fn read(object: &Bound<'_, PyAny>, what: &str, limits: &Limits) -> PyResult<Quadratic> {
        let Ok(formula) = object.cast::<PyExpr>() else {
            let (p, q) = fraction_parts(object)?;
            return Ok(Quadratic { p, q, d: Integer::ZERO });
        };
        let formula = &formula.get().0;
        let work = |limits: &Limits| Quadratic::of_formula(formula, limits);
        let found = run(object.py(), limits.clone(), work)?;
        let why = || Failure(Error::unsupported(format!("{what} of {object}")));
        Ok(found.ok_or_else(why)?)
    }

    fn terms(&self, limits: &Limits) -> Result<sorrel_prime::ContinuedFraction> {
        sorrel_prime::ContinuedFraction::new(&self.p, &self.q, &self.d, limits)
    }

    /// All terms, and as the last one a list of those that repeat for ever, if there are any.
    fn all_terms<'py>(&self, py: Python<'py>, limits: Limits) -> PyResult<Bound<'py, PyList>> {
        let work =
            |limits: &Limits| sorrel_prime::continued_fraction(&self.p, &self.q, &self.d, limits);
        let (terms, period) = run(py, limits, work)?;
        let written = write_integers(py, &terms)?;
        if !period.is_empty() {
            written.append(write_integers(py, &period)?)?;
        }
        Ok(written)
    }
}

/// The parts of a fraction plus a multiple of a square root: the fraction, how often the root is
/// taken, and the integer below it. Anything else gives nothing.
fn whole_and_root(x: &Expr, limits: &Limits) -> Result<Option<(Fraction, (Fraction, Integer))>> {
    let x = x.expand(limits)?;
    let terms = if matches!(x.kind(), Kind::Sum(_)) { x.parts()? } else { vec![x] };
    let (mut whole, mut root) = (Fraction::from(0), None);
    for term in terms {
        if let Some(number) = term.as_number() {
            whole = &whole + number;
            continue;
        }
        let (times, rest) = term.coefficient_and_rest()?;
        match (square_below(&rest)?, &root) {
            (Some(d), None) => root = Some((times, d)),
            _ => return Ok(None),
        }
    }
    Ok(Some((whole, root.unwrap_or((Fraction::from(0), Integer::ZERO)))))
}

/// The positive integer whose square root an expression is.
fn square_below(x: &Expr) -> Result<Option<Integer>> {
    let Kind::Power(base, exponent) = x.kind() else { return Ok(None) };
    let is_half = exponent.as_number() == Some(&Fraction::new(1, 2)?);
    let base = base.as_number().and_then(Fraction::to_integer);
    Ok(base.filter(|d| is_half && !d.is_negative()).cloned())
}

/// The largest integer that isn't above a number, which may be a formula with a square root.
pub(crate) fn whole_part(object: &Bound<'_, PyAny>, limits: &Limits) -> PyResult<Integer> {
    let x = Quadratic::read(object, "the whole part", limits)?;
    let first = x.terms(limits).map_err(Failure)?.next();
    Ok(first.unwrap_or(Ok(Integer::ZERO)).map_err(Failure)?)
}

/// The terms of the continued fraction of a rational number, or of one with a square root in it.
///
/// The part that repeats for ever, if there is one, comes last as a list of its own.
///
/// >>> from fractions import Fraction
/// >>> from sorrel import continued_fraction, sqrt
/// >>> continued_fraction(Fraction(3, 8))
/// [0, 2, 1, 2]
/// >>> continued_fraction((1 + sqrt(7)) / 3)
/// [[1, 4, 1, 1]]
#[pyfunction]
#[pyo3(signature = (x, **limits))]
pub fn continued_fraction<'py>(
    x: &Bound<'py, PyAny>,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<Bound<'py, PyList>> {
    let limits = read_limits(limits)?;
    Quadratic::read(x, "the continued fraction", &limits)?.all_terms(x.py(), limits)
}

/// The terms of the continued fraction of (p + s times the square root of d) / q.
///
/// The part that repeats for ever, if there is one, comes last as a list of its own.
///
/// >>> from sorrel import continued_fraction_periodic
/// >>> continued_fraction_periodic(3, 2, 7)
/// [2, [1, 4, 1, 1]]
/// >>> continued_fraction_periodic(4, 3, 0)
/// [1, 3]
#[pyfunction]
#[pyo3(signature = (p, q, d=None, s=None, **limits))]
pub fn continued_fraction_periodic<'py>(
    p: &Bound<'py, PyAny>,
    q: &Bound<'py, PyAny>,
    d: Option<&Bound<'py, PyAny>>,
    s: Option<&Bound<'py, PyAny>>,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<Bound<'py, PyList>> {
    let (py, p, q) = (p.py(), integer_argument(p)?, integer_argument(q)?);
    let d = d.map(integer_argument).transpose()?.unwrap_or(Integer::ZERO);
    let s = s.map(integer_argument).transpose()?.unwrap_or(Integer::ONE);
    Quadratic::new(p, q, &d, &s).all_terms(py, read_limits(limits)?)
}

/// The terms of a continued fraction, as they are asked for.
#[pyclass(module = "sorrel")]
pub struct Terms(sorrel_prime::ContinuedFraction);

#[pymethods]
impl Terms {
    fn __iter__(own: Bound<'_, Self>) -> Bound<'_, Self> {
        own
    }

    fn __next__<'py>(&mut self, py: Python<'py>) -> PyResult<Option<Bound<'py, PyAny>>> {
        let term = self.0.next().transpose().map_err(Failure)?;
        term.map(|term| write_integer(py, &term)).transpose()
    }
}

/// The terms of the continued fraction of a number, one after another. Those of a number with a
/// square root in it never end.
///
/// >>> from fractions import Fraction
/// >>> from itertools import islice
/// >>> from sorrel import continued_fraction_iterator, sqrt
/// >>> list(continued_fraction_iterator(Fraction(-3, 8)))
/// [-1, 1, 1, 1, 2]
/// >>> list(islice(continued_fraction_iterator(sqrt(3)), 7))
/// [1, 1, 2, 1, 2, 1, 2]
#[pyfunction]
pub fn continued_fraction_iterator(x: &Bound<'_, PyAny>) -> PyResult<Terms> {
    let none = Limits::none();
    let x = Quadratic::read(x, "the continued fraction", &none)?;
    Ok(Terms(x.terms(&none).map_err(Failure)?))
}

/// The fractions that the terms of a continued fraction come to, as they are asked for.
#[pyclass(module = "sorrel")]
pub struct Convergents {
    terms: Py<PyIterator>,
    so_far: sorrel_prime::Convergents,
}

#[pymethods]
impl Convergents {
    fn __iter__(own: Bound<'_, Self>) -> Bound<'_, Self> {
        own
    }

    fn __next__<'py>(&mut self, py: Python<'py>) -> PyResult<Option<Bound<'py, PyAny>>> {
        let Some(term) = self.terms.bind(py).clone().next() else { return Ok(None) };
        let (above, below) = fraction_parts(&term?)?;
        let term = Fraction::new(above, below).map_err(Failure)?;
        Ok(Some(write_rational(py, self.so_far.add(&term).map_err(Failure)?)?))
    }
}

/// The fractions that the terms of a continued fraction come to, one after another.
///
/// The terms may come from any iterator. A list at the end of a list stands for terms that repeat
/// for ever, as in the answers of `continued_fraction`.
///
/// >>> from itertools import islice
/// >>> from sorrel import continued_fraction_convergents
/// >>> list(continued_fraction_convergents([0, 2, 1, 2]))
/// [0, QQ(1, 2), QQ(1, 3), QQ(3, 8)]
/// >>> list(islice(continued_fraction_convergents([1, [2]]), 4))  # the square root of 2
/// [1, QQ(3, 2), QQ(7, 5), QQ(17, 12)]
#[pyfunction]
pub fn continued_fraction_convergents(terms: &Bound<'_, PyAny>) -> PyResult<Convergents> {
    let all = match terms.cast::<PyList>() {
        Ok(list) => with_period(list)?,
        Err(_) => terms.try_iter()?,
    };
    Ok(Convergents { terms: all.unbind(), so_far: sorrel_prime::Convergents::default() })
}

/// The entries of a list, where a list at the end is repeated for ever.
fn with_period<'py>(list: &Bound<'py, PyList>) -> PyResult<Bound<'py, PyIterator>> {
    let count = list.len();
    let last = count.checked_sub(1).map(|last| list.get_item(last)).transpose()?;
    let Some(period) = last.filter(|last| last.is_instance_of::<PyList>()) else {
        return list.try_iter();
    };
    let itertools = list.py().import("itertools")?;
    let for_ever = itertools.call_method1("cycle", (period,))?;
    itertools.call_method1("chain", (list.get_slice(0, count - 1), for_ever))?.try_iter()
}

/// The numbers below the line of unit fractions that add up to a positive rational number.
///
/// The algorithm is "Greedy", "Graham Jewett", "Takenouchi" or "Golomb".
///
/// >>> from fractions import Fraction
/// >>> from sorrel import egyptian_fraction
/// >>> egyptian_fraction(Fraction(3, 7))
/// [3, 11, 231]
/// >>> egyptian_fraction((3, 7), "Golomb")
/// [3, 15, 35]
#[pyfunction]
#[pyo3(signature = (r, algorithm="Greedy", **limits))]
pub fn egyptian_fraction<'py>(
    r: &Bound<'py, PyAny>,
    algorithm: &str,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<Bound<'py, PyList>> {
    let method = match algorithm {
        "Greedy" => Egyptian::Greedy,
        "Graham Jewett" => Egyptian::GrahamJewett,
        "Takenouchi" => Egyptian::Takenouchi,
        "Golomb" => Egyptian::Golomb,
        _ => return Err(PyValueError::new_err(format!("no algorithm is called {algorithm:?}"))),
    };
    let (above, below) = match r.cast::<PyTuple>() {
        Ok(pair) => two_numbers(pair)?,
        Err(_) => fraction_parts(r)?,
    };
    let x = Fraction::new(above, below).map_err(Failure)?;
    let work = |limits: &Limits| sorrel_prime::egyptian_fraction(&x, method, limits);
    write_integers(r.py(), &run(r.py(), read_limits(limits)?, work)?)
}

/// The two numbers of a pair, above and below the line.
fn two_numbers(pair: &Bound<'_, PyTuple>) -> PyResult<(Integer, Integer)> {
    let wrong = |_| PyTypeError::new_err("a fraction is a number or a pair of integers");
    let [above, below] = whole_arguments(pair.as_any())?.try_into().map_err(wrong)?;
    Ok((above, below))
}
