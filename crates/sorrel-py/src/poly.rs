//! Between expressions and polynomials, for the class `Poly` of Python and for whatever factors or cancels
//! expressions.
//!
//! A `Poly` is a polynomial together with its generators, the expressions that its variables stand for. The
//! place of a variable tells which one that is. Its name doesn't, because two symbols may have the same name.

use crate::convert::{Convert, Plain, convert, place_variables, terms};
use crate::element::{Answer, read_value, whole_argument, wrap};
use crate::errors::Failure;
use crate::expression::{expr_argument, wrap_expr, wrap_tuple};
use crate::operators::ring_of;
use crate::ring::PyRing;
use crate::rings::{AnyRing, Element, Listed, Value, Variables, each};
use crate::work::{read_limits, run};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList, PyTuple};
use sorrel_base::{Error, Limits, Result};
use sorrel_expr::{Expr, FactorList, Factoring, Polynomials, lowest_terms, variable_names};
use sorrel_int::{Fraction, Integer};
use sorrel_mpoly::Order;
use sorrel_ring::{QQ, ZZ};
use std::sync::Arc;

/// Reads generators, which come one by one or as a list.
pub fn read_generators(gens: &Bound<'_, PyTuple>) -> PyResult<Vec<Expr>> {
    let first = (gens.len() == 1).then(|| gens.get_item(0)).transpose()?;
    let list =
        first.filter(|list| list.is_instance_of::<PyList>() || list.is_instance_of::<PyTuple>());
    let list = list.unwrap_or_else(|| gens.clone().into_any());
    let generator = |object: Bound<'_, PyAny>| {
        let generator = expr_argument(&object)?;
        let why = || Error::invalid(format!("{object} is a number, and no generator"));
        if generator.as_number().is_some() { Err(Failure(why()).into()) } else { Ok(generator) }
    };
    list.try_iter()?.map(|object| generator(object?)).collect()
}

/// The polynomials over a ring in variables that stand for these generators. Without any, it is the ring.
/// A polynomial is a list of terms, also with a single variable, so that all of them have the same methods.
fn ring_over(base: &AnyRing, generators: &[Expr]) -> Result<AnyRing> {
    let names = variable_names(generators);
    let is_ring = names.is_empty();
    let variables = if is_ring { Variables::None } else { Variables::Several(names, Order::Lex) };
    each!(AnyRing, base, base => base.polynomials(&variables))
}

/// What Python gets for polynomials: their generators, and the polynomials in one ring. That is over ZZ if
/// all coefficients are integers, and else over QQ.
type Wrapped<'py> = (Bound<'py, PyTuple>, Bound<'py, PyList>);

fn wrap_polynomials<'py>(py: Python<'py>, polys: &Polynomials) -> PyResult<Wrapped<'py>> {
    let mut numbers = polys.polys().iter().flat_map(|f| f.coefficients());
    let is_whole = numbers.all(|number| number.to_integer().is_some());
    let base = if is_whole { Listed::any(Arc::new(ZZ)) } else { Listed::any(Arc::new(QQ)) };
    let ring = ring_over(&base, polys.generators()).map_err(Failure)?;
    let own = Arc::new(polys.ring().clone());
    let wrapped = polys.polys().iter().map(|f| {
        let f = Listed::keep(Element { ring: Arc::clone(&own), value: f.clone() });
        wrap(py, convert(&f, &ring).map_err(Failure)?)
    });
    let list = PyList::new(py, wrapped.collect::<PyResult<Vec<_>>>()?)?;
    Ok((wrap_tuple(py, polys.generators().to_vec())?, list))
}

/// Reads expressions as polynomials in the same variables. Gives what the variables stand for, and the
/// polynomials. The given generators come first. Without any, everything is a generator that isn't a number.
///
/// Without `expand`, nothing is multiplied out, so that a sum in a product is a generator, too.
#[pyfunction]
#[pyo3(signature = (exprs, gens, expand=true, **limits))]
pub fn read_polynomials<'py>(
    exprs: Vec<Bound<'py, PyAny>>,
    gens: &Bound<'py, PyTuple>,
    expand: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<Wrapped<'py>> {
    let (py, gens) = (gens.py(), read_generators(gens)?);
    let exprs = exprs.iter().map(expr_argument).collect::<PyResult<Vec<_>>>()?;
    let read = if expand { Polynomials::new } else { Polynomials::from_expanded };
    let polys = run(py, read_limits(limits)?, |limits| read(&exprs, &gens, limits))?;
    wrap_polynomials(py, &polys)
}

/// The number that stands for a coefficient in an expression. For a number modulo n that is the one nearest
/// to 0.
fn nearest(number: Plain) -> Fraction {
    match number {
        Plain::Integer(n) => n.into(),
        Plain::Fraction(x) => x,
        Plain::Residue(a, n) if &a + &a > n => (a - n).into(),
        Plain::Residue(a, _) => a.into(),
    }
}

/// A polynomial over ZZ with each coefficient replaced by the number nearest to 0 that differs from it by a
/// multiple of p.
#[pyfunction]
pub fn truncated<'py>(f: &Bound<'py, PyAny>, p: &Bound<'py, PyAny>) -> Answer<'py> {
    let (py, p) = (f.py(), whole_argument(p)?);
    let Value::IntegerSeveral(f) = read_value(f)? else {
        return Err(Failure(Error::unsupported("trunc for polynomials that aren't over ZZ")).into());
    };
    let modulus = p.abs();
    let term = |(exponents, c): (Vec<u64>, &Integer)| {
        let number = nearest(Plain::Residue(c.div_rem(&modulus)?.1, modulus.clone()));
        Ok((exponents, number.numerator().clone()))
    };
    let terms = f.ring.terms(&f.value).map(term).collect::<Result<Vec<_>>>().map_err(Failure)?;
    wrap(py, f.with(f.ring.from_terms(terms).map_err(Failure)?))
}

/// The terms of a `Poly`: the exponents of its first `given` generators, and what stands in front of them
/// as an expression in the other ones.
#[pyfunction]
pub fn polynomial_terms<'py>(
    f: &Bound<'py, PyAny>,
    gens: &Bound<'py, PyTuple>,
    given: usize,
) -> PyResult<Vec<(Bound<'py, PyTuple>, Bound<'py, PyAny>)>> {
    let (py, gens) = (f.py(), read_generators(gens)?);
    let others = gens.get(given..).unwrap_or_default();
    let terms = terms(&read_value(f)?).map_err(Failure)?;
    let given = gens.len() - others.len();
    let coefficient = |terms: &[(Vec<u64>, Plain)]| {
        let numbers = terms.iter().map(|(e, c)| (e[given..].to_vec(), nearest(c.clone())));
        let polys = Polynomials::from_terms(others, 0, numbers)?;
        polys.expression(&polys.polys()[0], &Limits::none())
    };
    // The terms are sorted, so the ones that belong together are next to each other.
    let chunks = terms.chunk_by(|(a, _), (b, _)| a[..given] == b[..given]);
    let pair = |terms: &[(Vec<u64>, Plain)]| {
        let exponents = PyTuple::new(py, &terms[0].0[..given])?;
        Ok((exponents, wrap_expr(py, coefficient(terms).map_err(Failure)?)?))
    };
    chunks.map(pair).collect()
}

/// A polynomial in one variable as the list of its coefficients, which has more methods.
#[pyfunction]
pub fn as_dense<'py>(f: &Bound<'py, PyAny>) -> Answer<'py> {
    let value = read_value(f)?;
    let (base, _, variables) = each!(AnyRing, &ring_of(&value), ring => ring.parts());
    let Variables::Several(mut names, _) = variables else { return Ok(f.clone()) };
    if names.len() != 1 {
        let why = format!("{f} has {} variables, and this needs a single one", names.len());
        return Err(Failure(Error::invalid(why)).into());
    }
    let variable = Variables::One(names.swap_remove(0));
    let ring = each!(AnyRing, &base, base => base.polynomials(&variable)).map_err(Failure)?;
    wrap(f.py(), convert(&value, &ring).map_err(Failure)?)
}

/// The expression that a polynomial stands for, or the number. If only the first `given` generators are
/// those of a `Poly`, there is one term for each product of their powers.
#[pyfunction]
#[pyo3(signature = (f, gens, given, **limits))]
pub fn polynomial_expression<'py>(
    f: &Bound<'py, PyAny>,
    gens: &Bound<'py, PyTuple>,
    given: usize,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, gens) = (f.py(), read_generators(gens)?);
    let terms = terms(&read_value(f)?).map_err(Failure)?;
    let expr = run(py, read_limits(limits)?, |limits| {
        let terms = terms.into_iter().map(|(exponents, number)| (exponents, nearest(number)));
        let polys = Polynomials::from_terms(&gens, given, terms)?;
        polys.expression(&polys.polys()[0], limits)
    })?;
    wrap_expr(py, expr)
}

/// The polynomials over a ring of numbers in variables that stand for these generators.
#[pyfunction]
pub fn polynomial_ring(base: &PyRing, gens: &Bound<'_, PyTuple>) -> PyResult<PyRing> {
    Ok(PyRing(ring_over(&base.0, &read_generators(gens)?).map_err(Failure)?))
}

/// A polynomial in another ring, where its variable i gets the place `places[i]`. `None` is for a variable
/// that doesn't occur in it.
#[pyfunction]
pub fn with_places<'py>(
    f: &Bound<'py, PyAny>,
    places: Vec<Option<usize>>,
    ring: &PyRing,
) -> Answer<'py> {
    wrap(f.py(), place_variables(&read_value(f)?, &places, &ring.0).map_err(Failure)?)
}

/// The number in front, and the factors: for each one its generators, its polynomial and its exponent.
type Listing<'py> = (Bound<'py, PyAny>, Vec<Bound<'py, PyTuple>>);

fn wrap_list<'py>(py: Python<'py>, list: FactorList) -> PyResult<Listing<'py>> {
    let factor = |(polys, exponent): (Polynomials, Expr)| {
        let (gens, list) = wrap_polynomials(py, &polys)?;
        (gens, list.get_item(0)?, wrap_expr(py, exponent)?).into_pyobject(py)
    };
    let factors = list.factors.into_iter().map(factor).collect::<PyResult<_>>()?;
    Ok((wrap_expr(py, list.unit)?, factors))
}

/// The factors above and below the fraction line, or the square-free parts.
#[pyfunction]
#[pyo3(signature = (expr, gens, square_free=false, **limits))]
pub fn factor_lists<'py>(
    expr: &Bound<'py, PyAny>,
    gens: &Bound<'py, PyTuple>,
    square_free: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<(Listing<'py>, Listing<'py>)> {
    let (py, expr) = (expr.py(), expr_argument(expr)?);
    let how = Factoring { generators: read_generators(gens)?, square_free, keeps_sums: false };
    let [above, below] = run(py, read_limits(limits)?, |limits| how.lists(&expr, limits))?;
    Ok((wrap_list(py, above)?, wrap_list(py, below)?))
}

/// Two polynomials divided by everything that they have in common.
#[pyfunction]
#[pyo3(signature = (above, below, gens, **limits))]
pub fn in_lowest_terms<'py>(
    above: &Bound<'py, PyAny>,
    below: &Bound<'py, PyAny>,
    gens: &Bound<'py, PyTuple>,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<Bound<'py, PyTuple>> {
    let (py, gens) = (gens.py(), read_generators(gens)?);
    let (above, below) = (expr_argument(above)?, expr_argument(below)?);
    let work = |limits: &_| lowest_terms(&above, &below, &gens, limits);
    let (above, below) = run(py, read_limits(limits)?, work)?;
    wrap_tuple(py, vec![above, below])
}
