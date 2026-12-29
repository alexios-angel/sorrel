//! What polynomials in one variable over ZZ and QQ can do: real roots, and ways to take them apart.

use crate::convert::{convert, with_quotients};
use crate::element::wrap;
use crate::errors::Failure;
use crate::operators::ring_of;
use crate::ring::element;
use crate::rings::{Element, Listed, Value, each};
use crate::work::run;
use pyo3::prelude::*;
use pyo3::types::{PyFloat, PyList, PyTuple};
use sorrel_base::{Error, Limits};
use sorrel_factor::{Interval, RootSearch, count_real_roots, real_roots, refine_root};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{Integers, QQ, Rationals, Ring, ZZ, common_denominator};
use std::sync::Arc;

fn refusal(f: &Value, what: &str) -> PyErr {
    let ring = each!(AnyRing, &ring_of(f), ring => crate::convert::Convert::code(&**ring));
    Failure(Error::unsupported(format!("{what} in {ring}"))).into()
}

/// The polynomial with integers in place of fractions. Its roots stay the same.
fn with_integers(f: &Value) -> PyResult<(PolyRing<Integers>, Poly<Integers>)> {
    match f {
        Value::IntegerPolys(f) => Ok(((*f.ring).clone(), f.value.clone())),
        Value::RationalPolys(f) => {
            Ok((PolyRing::new(ZZ, f.ring.variable()), common_denominator(&f.value).0))
        }
        _ => Err(refusal(f, "real roots")),
    }
}

/// The polynomial over QQ.
fn with_fractions(f: &Value, what: &str) -> PyResult<Element<PolyRing<Rationals>>> {
    let ring = with_quotients(&ring_of(f)).map_err(Failure)?;
    match convert(f, &ring).map_err(Failure)? {
        Value::RationalPolys(f) => Ok(f),
        _ => Err(refusal(f, what)),
    }
}

fn wrap_all<'py>(
    py: Python<'py>,
    f: &Element<PolyRing<Rationals>>,
    list: Vec<Poly<Rationals>>,
) -> PyResult<Bound<'py, PyList>> {
    let wrapped = list.into_iter().map(|g| wrap(py, f.with(g)));
    PyList::new(py, wrapped.collect::<PyResult<Vec<_>>>()?)
}

pub fn decompose<'py>(py: Python<'py>, f: &Value, limits: Limits) -> PyResult<Bound<'py, PyList>> {
    if let Value::IntegerPolys(f) = f {
        let parts = run(py, limits, |limits| f.ring.decompose(&f.value, limits))?;
        let wrapped = parts.into_iter().map(|g| wrap(py, f.with(g)));
        return PyList::new(py, wrapped.collect::<PyResult<Vec<_>>>()?);
    }
    let f = with_fractions(f, "decompositions")?;
    wrap_all(py, &f, run(py, limits, |limits| f.ring.decompose(&f.value, limits))?)
}

pub fn sturm<'py>(py: Python<'py>, f: &Value, limits: Limits) -> PyResult<Bound<'py, PyList>> {
    let f = with_fractions(f, "Sturm's chains")?;
    wrap_all(py, &f, run(py, limits, |limits| f.ring.sturm(&f.value, limits))?)
}

pub fn gff_list<'py>(py: Python<'py>, f: &Value, limits: Limits) -> PyResult<Bound<'py, PyList>> {
    let own = ring_of(f);
    if let Value::IntegerPolys(f) = f {
        // Without a highest coefficient of 1 the factors would have fractions.
        let top = f.ring.constant(f.value.last().cloned().unwrap_or(Integer::ONE));
        f.ring.divide(&f.value, &top).map_err(Failure)?;
    }
    let f = with_fractions(f, "factorial factors")?;
    let parts = run(py, limits, |limits| f.ring.factorial_factors(&f.value, limits))?;
    let pair = |(g, k): (Poly<Rationals>, usize)| {
        (wrap(py, convert(&f.with(g), &own).map_err(Failure)?)?, k).into_pyobject(py)
    };
    PyList::new(py, parts.into_iter().map(pair).collect::<PyResult<Vec<_>>>()?)
}

fn fraction(number: Option<&Bound<'_, PyAny>>) -> PyResult<Option<Fraction>> {
    number.map(|number| element(&QQ, number)).transpose()
}

/// A bound for the length of an interval. It may be a rounded number, because it isn't part of the answer.
fn length(eps: Option<&Bound<'_, PyAny>>) -> PyResult<Option<Fraction>> {
    match eps.and_then(|eps| eps.cast::<PyFloat>().ok()) {
        Some(eps) => Ok(Some(Fraction::from_f64(eps.value()).map_err(Failure)?)),
        None => fraction(eps),
    }
}

fn wrap_interval<'py>(py: Python<'py>, interval: Interval) -> PyResult<Bound<'py, PyTuple>> {
    let ring = Arc::new(QQ);
    let ends =
        interval.map(|value| wrap(py, Listed::keep(Element { ring: Arc::clone(&ring), value })));
    PyTuple::new(py, ends.into_iter().collect::<PyResult<Vec<_>>>()?)
}

/// The bounds for a search as Python gives them: shorter than `eps`, from `inf` to `sup`.
pub type Bounds<'a, 'py> = [Option<&'a Bound<'py, PyAny>>; 3];

pub fn intervals<'py>(
    py: Python<'py>,
    f: &Value,
    [eps, inf, sup]: Bounds<'_, 'py>,
    limits: Limits,
) -> PyResult<Bound<'py, PyList>> {
    let (ring, f) = with_integers(f)?;
    let search = RootSearch { from: fraction(inf)?, to: fraction(sup)?, eps: length(eps)? };
    let roots = run(py, limits, |limits| real_roots(&ring, &f, &search, limits))?;
    let pair =
        |(interval, k): (Interval, usize)| (wrap_interval(py, interval)?, k).into_pyobject(py);
    PyList::new(py, roots.into_iter().map(pair).collect::<PyResult<Vec<_>>>()?)
}

pub fn refined<'py>(
    py: Python<'py>,
    f: &Value,
    ends: [&Bound<'py, PyAny>; 2],
    eps: Option<&Bound<'py, PyAny>>,
    steps: Option<usize>,
    limits: Limits,
) -> PyResult<Bound<'py, PyTuple>> {
    let (ring, f) = with_integers(f)?;
    let interval = [element(&QQ, ends[0])?, element(&QQ, ends[1])?];
    let eps = length(eps)?;
    let work = |limits: &Limits| refine_root(&ring, &f, &interval, eps.as_ref(), steps, limits);
    wrap_interval(py, run(py, limits, work)?)
}

pub fn count_roots(
    py: Python<'_>,
    f: &Value,
    inf: Option<&Bound<'_, PyAny>>,
    sup: Option<&Bound<'_, PyAny>>,
    limits: Limits,
) -> PyResult<usize> {
    let (ring, f) = with_integers(f)?;
    let (inf, sup) = (fraction(inf)?, fraction(sup)?);
    run(py, limits, |limits| count_real_roots(&ring, &f, inf.as_ref(), sup.as_ref(), limits))
}
