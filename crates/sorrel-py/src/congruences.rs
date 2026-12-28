//! Roots, logarithms and remainders modulo a number, and continued fractions.

use crate::element::{Answer, whole_argument, wrap};
use crate::errors::Failure;
use crate::numbers::write_integer;
use crate::primes::fraction_parts;
use crate::rings::{Element, Listed};
use crate::work::{read_limits, run};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList, PyTuple};
use sorrel_base::{Error, Limits};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::QQ;
use std::sync::Arc;

/// A fraction as one of Sorrel's own numbers, which prints as 1/2.
pub(crate) fn write_rational<'py>(py: Python<'py>, x: Fraction) -> Answer<'py> {
    wrap(py, Listed::keep(Element { ring: Arc::new(QQ), value: x }))
}

/// The numbers of a list, which may be Python's or Sorrel's own.
fn whole_arguments(objects: &Bound<'_, PyAny>) -> PyResult<Vec<Integer>> {
    let mut found = Vec::new();
    for object in objects.try_iter()? {
        found.push(whole_argument(&object?)?);
    }
    Ok(found)
}

/// A list of numbers for Python.
fn write_integers<'py>(py: Python<'py>, numbers: &[Integer]) -> PyResult<Bound<'py, PyList>> {
    let written: PyResult<Vec<_>> = numbers.iter().map(|n| write_integer(py, n)).collect();
    PyList::new(py, written?)
}

/// The Jacobi symbol of `m` over an odd positive `n`, which is 0, 1 or -1.
///
/// >>> from sorrel import jacobi_symbol
/// >>> jacobi_symbol(45, 77), jacobi_symbol(60, 121)
/// (-1, 1)
#[pyfunction]
#[pyo3(signature = (m, n))]
pub fn jacobi_symbol(m: &Bound<'_, PyAny>, n: &Bound<'_, PyAny>) -> PyResult<i32> {
    let (m, n) = (whole_argument(m)?, whole_argument(n)?);
    Ok(m.jacobi(&n).map_err(Failure)?)
}

/// The Legendre symbol of `a` over an odd prime `p`, which is 0, 1 or -1.
///
/// >>> from sorrel import legendre_symbol
/// >>> [legendre_symbol(i, 7) for i in range(7)]
/// [0, 1, 1, -1, 1, -1, -1]
#[pyfunction]
#[pyo3(signature = (a, p, **limits))]
pub fn legendre_symbol(
    a: &Bound<'_, PyAny>,
    p: &Bound<'_, PyAny>,
    limits: Option<&Bound<'_, PyDict>>,
) -> PyResult<i32> {
    let (py, a, p) = (a.py(), whole_argument(a)?, whole_argument(p)?);
    let is_prime = run(py, read_limits(limits)?, |limits| sorrel_prime::is_prime(&p, limits))?;
    if !is_prime || p == Integer::from(2) {
        return Err(PyValueError::new_err(format!("p should be an odd prime, not {p}")));
    }
    Ok(a.jacobi(&p).map_err(Failure)?)
}

/// The smallest exponent that takes `a` to 1 modulo `n`.
///
/// >>> from sorrel import n_order
/// >>> n_order(3, 7), n_order(4, 7)
/// (6, 3)
#[pyfunction]
#[pyo3(signature = (a, n, **limits))]
pub fn n_order<'py>(
    a: &Bound<'py, PyAny>,
    n: &Bound<'py, PyAny>,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, a, n) = (a.py(), whole_argument(a)?, whole_argument(n)?);
    let work = |limits: &Limits| sorrel_prime::multiplicative_order(&a, &n, limits);
    let found = run(py, read_limits(limits)?, work)?;
    write_integer(py, &found)
}

/// The smallest number whose powers are all the numbers coprime to `p`, or nothing if there is none.
///
/// >>> from sorrel import primitive_root
/// >>> primitive_root(19), primitive_root(21) is None
/// (2, True)
#[pyfunction]
#[pyo3(signature = (p, smallest=true, **limits))]
pub fn primitive_root<'py>(
    p: &Bound<'py, PyAny>,
    smallest: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, p) = (p.py(), whole_argument(p)?);
    if !smallest {
        let what = "primitive_root(smallest=False), which gives any root instead of the smallest";
        return Err(Failure(Error::unsupported(what)).into());
    }
    if p <= Integer::ONE {
        return Err(PyValueError::new_err("p should be an integer greater than 1"));
    }
    let found = run(py, read_limits(limits)?, |limits| sorrel_prime::primitive_root(&p, limits))?;
    match found {
        Some(root) => write_integer(py, &root),
        None => Ok(py.None().into_bound(py)),
    }
}

/// Whether the powers of `a` are all the numbers coprime to `p`.
///
/// >>> from sorrel import is_primitive_root
/// >>> is_primitive_root(3, 10), is_primitive_root(9, 10)
/// (True, False)
#[pyfunction]
#[pyo3(signature = (a, p, **limits))]
pub fn is_primitive_root(
    a: &Bound<'_, PyAny>,
    p: &Bound<'_, PyAny>,
    limits: Option<&Bound<'_, PyDict>>,
) -> PyResult<bool> {
    let (py, a, p) = (a.py(), whole_argument(a)?, whole_argument(p)?);
    let work = |limits: &Limits| sorrel_prime::is_primitive_root(&a, &p, limits);
    run(py, read_limits(limits)?, work)
}

/// A square root of `a` modulo `p`, or all of them with `all_roots=True`.
///
/// The one root is the smaller of a pair, and nothing comes back when there is none.
///
/// >>> from sorrel import sqrt_mod
/// >>> sqrt_mod(11, 43), sqrt_mod(17, 32, True)
/// (21, [7, 9, 23, 25])
#[pyfunction]
#[pyo3(signature = (a, p, all_roots=false, **limits))]
pub fn sqrt_mod<'py>(
    a: &Bound<'py, PyAny>,
    p: &Bound<'py, PyAny>,
    all_roots: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, a, p) = (a.py(), whole_argument(a)?, whole_argument(p)?);
    let roots = run(py, read_limits(limits)?, |limits| sorrel_prime::sqrt_mod(&a, &p, limits))?;
    if all_roots {
        return Ok(write_integers(py, &roots)?.into_any());
    }
    match smaller_root(&roots, &p.abs()) {
        Some(root) => write_integer(py, &root),
        None => Ok(py.None().into_bound(py)),
    }
}

/// The smaller number of a root and its opposite, taking the smallest root that there is.
fn smaller_root(roots: &[Integer], p: &Integer) -> Option<Integer> {
    let half = p >> 1;
    let mut middle = None;
    for root in roots {
        match root.cmp(&half) {
            std::cmp::Ordering::Less => return Some(root.clone()),
            std::cmp::Ordering::Greater => return Some(p - root),
            std::cmp::Ordering::Equal => middle = Some(root.clone()),
        }
    }
    middle
}

/// A root x with x to the `n` equal to `a` modulo `p`, or all of them with `all_roots=True`.
///
/// >>> from sorrel import nthroot_mod
/// >>> nthroot_mod(11, 4, 19), nthroot_mod(11, 4, 19, True)
/// (8, [8, 11])
#[pyfunction]
#[pyo3(signature = (a, n, p, all_roots=false, **limits))]
pub fn nthroot_mod<'py>(
    a: &Bound<'py, PyAny>,
    n: u64,
    p: &Bound<'py, PyAny>,
    all_roots: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, a, p) = (a.py(), whole_argument(a)?, whole_argument(p)?);
    if n == 2 {
        return sqrt_mod(&write_integer(py, &a)?, &write_integer(py, &p)?, all_roots, limits);
    }
    let work = |limits: &Limits| sorrel_prime::nthroot_mod(&a, n, &p, limits);
    let roots = run(py, read_limits(limits)?, work)?;
    if all_roots {
        return Ok(write_integers(py, &roots)?.into_any());
    }
    match roots.first() {
        Some(root) => write_integer(py, root),
        None => Ok(py.None().into_bound(py)),
    }
}

/// Whether `a` is a square modulo `p`.
///
/// >>> from sorrel import is_quad_residue
/// >>> is_quad_residue(21, 100), is_quad_residue(21, 120)
/// (True, False)
#[pyfunction]
#[pyo3(signature = (a, p, **limits))]
pub fn is_quad_residue(
    a: &Bound<'_, PyAny>,
    p: &Bound<'_, PyAny>,
    limits: Option<&Bound<'_, PyDict>>,
) -> PyResult<bool> {
    let (py, a, p) = (a.py(), whole_argument(a)?, whole_argument(p)?);
    let work = |limits: &Limits| sorrel_prime::is_quad_residue(&a, &p, limits);
    run(py, read_limits(limits)?, work)
}

/// All the squares modulo `p`, ascending.
///
/// >>> from sorrel import quadratic_residues
/// >>> quadratic_residues(7)
/// [0, 1, 2, 4]
#[pyfunction]
#[pyo3(signature = (p, **limits))]
pub fn quadratic_residues<'py>(
    p: &Bound<'py, PyAny>,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<Bound<'py, PyList>> {
    let (py, p) = (p.py(), whole_argument(p)?);
    let work = |limits: &Limits| sorrel_prime::quadratic_residues(&p, limits);
    let found = run(py, read_limits(limits)?, work)?;
    write_integers(py, &found)
}

/// The smallest exponent x with b to the x equal to `a` modulo `n`.
///
/// >>> from sorrel import discrete_log
/// >>> discrete_log(41, 15, 7)
/// 3
#[pyfunction]
#[pyo3(signature = (n, a, b, order=None, prime_order=None, **limits))]
pub fn discrete_log<'py>(
    n: &Bound<'py, PyAny>,
    a: &Bound<'py, PyAny>,
    b: &Bound<'py, PyAny>,
    order: Option<&Bound<'py, PyAny>>,
    prime_order: Option<&Bound<'py, PyAny>>,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    // The order of the base is found again here, so a given one would only have to be checked.
    let (_, _) = (order, prime_order);
    let (py, n, a) = (n.py(), whole_argument(n)?, whole_argument(a)?);
    let b = whole_argument(b)?;
    let work = |limits: &Limits| sorrel_prime::discrete_log(&n, &a, &b, limits);
    let found = run(py, read_limits(limits)?, work)?;
    write_integer(py, &found)
}

/// The number c with a times c equal to 1 modulo `m`, which has the sign of `m`.
///
/// >>> from sorrel import mod_inverse
/// >>> mod_inverse(3, 11), mod_inverse(-3, 11)
/// (4, 7)
#[pyfunction]
#[pyo3(signature = (a, m))]
pub fn mod_inverse<'py>(a: &Bound<'py, PyAny>, m: &Bound<'py, PyAny>) -> Answer<'py> {
    let (py, a, m) = (a.py(), whole_argument(a)?, whole_argument(m)?);
    if m.abs().is_one() {
        return Err(PyValueError::new_err(format!("inverse of {a} mod {m} does not exist")));
    }
    let Ok(found) = a.inverse_mod(&m) else {
        return Err(PyValueError::new_err(format!("inverse of {a} mod {m} does not exist")));
    };
    match m.is_negative() && !found.is_zero() {
        true => write_integer(py, &(&found + &m)),
        false => write_integer(py, &found),
    }
}

/// The number that leaves the remainders `v` for the moduli `m`, and the modulus of all such
/// numbers, or nothing when there is no such number.
///
/// The moduli need not be coprime. `check=False` says that they are, and is refused when they are
/// not, because the answer would be wrong.
///
/// >>> from sorrel import crt
/// >>> crt([99, 97, 95], [49, 76, 65])
/// (639985, 912285)
/// >>> crt([12, 6, 17], [3, 4, 2]) is None
/// True
#[pyfunction]
#[pyo3(signature = (m, v, symmetric=false, check=true, **limits))]
pub fn crt<'py>(
    m: &Bound<'py, PyAny>,
    v: &Bound<'py, PyAny>,
    symmetric: bool,
    check: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, moduli, remainders) = (m.py(), whole_arguments(m)?, whole_arguments(v)?);
    if moduli.len() != remainders.len() {
        return Err(PyValueError::new_err("there are as many remainders as moduli"));
    }
    let product = moduli.iter().fold(Integer::ONE, |product, m| product * m.abs());
    let pairs: Vec<(Integer, Integer)> = remainders.into_iter().zip(moduli).collect();
    let work = |limits: &Limits| sorrel_prime::solve_congruences(&pairs, limits);
    let found = run(py, read_limits(limits)?, work)?;
    if !check && found.as_ref().is_none_or(|(_, modulus)| modulus != &product) {
        let what = "crt(check=False) for moduli that have a factor in common";
        return Err(Failure(Error::unsupported(what)).into());
    }
    answer_of_congruences(py, found, symmetric)
}

/// The answer of a set of congruences, as a pair of numbers or as nothing.
fn answer_of_congruences<'py>(
    py: Python<'py>,
    found: Option<(Integer, Integer)>,
    symmetric: bool,
) -> Answer<'py> {
    let Some((value, modulus)) = found else {
        return Ok(py.None().into_bound(py));
    };
    // The symmetric remainder is the one of the pair that is closer to zero.
    let value = match symmetric && value > (&modulus >> 1) {
        true => &value - &modulus,
        false => value,
    };
    let pair = (write_integer(py, &value)?, write_integer(py, &modulus)?);
    Ok(pair.into_pyobject(py)?.into_any())
}

/// The number that leaves each remainder for its modulus, and the modulus of all such numbers.
///
/// Each argument is a pair of a remainder and a modulus, and the moduli need not be coprime.
///
/// >>> from sorrel import solve_congruence
/// >>> solve_congruence((2, 3), (3, 5), (2, 7))
/// (23, 105)
/// >>> solve_congruence((2, 3), (4, 6)) is None
/// True
#[pyfunction]
#[pyo3(signature = (*pairs, symmetric=false, check=true, **limits))]
pub fn solve_congruence<'py>(
    pairs: &Bound<'py, PyTuple>,
    symmetric: bool,
    check: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let _ = check;
    let py = pairs.py();
    let mut congruences = Vec::new();
    for pair in pairs.iter() {
        let pair = whole_arguments(&pair)?;
        let [remainder, modulus] = pair.try_into().map_err(|_| wrong_pair())?;
        congruences.push((remainder, modulus));
    }
    let work = |limits: &Limits| sorrel_prime::solve_congruences(&congruences, limits);
    let found = run(py, read_limits(limits)?, work)?;
    answer_of_congruences(py, found, symmetric)
}

/// The error for an argument that should be a pair of numbers.
fn wrong_pair() -> PyErr {
    PyTypeError::new_err("every congruence is a pair of a remainder and a modulus")
}

/// The terms of the continued fraction of a rational number.
///
/// >>> from fractions import Fraction
/// >>> from sorrel import continued_fraction
/// >>> continued_fraction(Fraction(3, 8))
/// [0, 2, 1, 2]
#[pyfunction]
#[pyo3(signature = (x, **limits))]
pub fn continued_fraction<'py>(
    x: &Bound<'py, PyAny>,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<Bound<'py, PyList>> {
    let py = x.py();
    let (above, below) = fraction_parts(x)?;
    let work =
        |limits: &Limits| sorrel_prime::continued_fraction(&above, &below, &Integer::ZERO, limits);
    let (terms, _) = run(py, read_limits(limits)?, work)?;
    write_integers(py, &terms)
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
    let (py, p, q) = (p.py(), whole_argument(p)?, whole_argument(q)?);
    let d = d.map(whole_argument).transpose()?.unwrap_or(Integer::ZERO);
    let s = s.map(whole_argument).transpose()?.unwrap_or(Integer::ONE);
    // A root that is taken s times is the root of s squared times d, and a negative s turns the
    // fraction around instead.
    let (p, q) = if s.is_negative() { (-p, -q) } else { (p, q) };
    let d = d * (&s * &s);
    let work = |limits: &Limits| sorrel_prime::continued_fraction(&p, &q, &d, limits);
    let (terms, period) = run(py, read_limits(limits)?, work)?;
    let mut written: Vec<Bound<'py, PyAny>> = Vec::new();
    for term in &terms {
        written.push(write_integer(py, term)?);
    }
    if !period.is_empty() {
        written.push(write_integers(py, &period)?.into_any());
    }
    PyList::new(py, written)
}

/// The fractions that the terms of a continued fraction come to, one term after another.
///
/// >>> from sorrel import continued_fraction_convergents
/// >>> list(continued_fraction_convergents([0, 2, 1, 2]))
/// [0, QQ(1, 2), QQ(1, 3), QQ(3, 8)]
#[pyfunction]
#[pyo3(signature = (terms, **limits))]
pub fn continued_fraction_convergents<'py>(
    terms: &Bound<'py, PyAny>,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<Bound<'py, PyList>> {
    let py = terms.py();
    let limits = read_limits(limits)?;
    let mut whole = Vec::new();
    for term in terms.try_iter()? {
        let term = term?;
        if term.cast::<PyList>().is_ok() {
            let what = "the convergents of a continued fraction that repeats for ever";
            return Err(Failure(Error::unsupported(what)).into());
        }
        whole.push(whole_argument(&term)?);
    }
    let found = run(py, limits, |limits| sorrel_prime::convergents(&whole, limits))?;
    let written: PyResult<Vec<_>> = found.into_iter().map(|x| write_rational(py, x)).collect();
    PyList::new(py, written?)
}

/// The numbers below the line of unit fractions that add up to a positive rational number.
///
/// >>> from fractions import Fraction
/// >>> from sorrel import egyptian_fraction
/// >>> egyptian_fraction(Fraction(3, 7))
/// [3, 11, 231]
/// >>> egyptian_fraction((3, 7))
/// [3, 11, 231]
#[pyfunction]
#[pyo3(signature = (r, algorithm="Greedy", **limits))]
pub fn egyptian_fraction<'py>(
    r: &Bound<'py, PyAny>,
    algorithm: &str,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<Bound<'py, PyList>> {
    let py = r.py();
    if algorithm != "Greedy" {
        let what = format!("the {algorithm} method for Egyptian fractions");
        return Err(Failure(Error::unsupported(what)).into());
    }
    let (above, below) = match r.cast::<PyTuple>() {
        Ok(pair) => two_numbers(pair)?,
        Err(_) => fraction_parts(r)?,
    };
    let x = Fraction::new(above, below).map_err(Failure)?;
    let work = |limits: &Limits| sorrel_prime::egyptian_fraction(&x, limits);
    let found = run(py, read_limits(limits)?, work)?;
    write_integers(py, &found)
}

/// The two numbers of a pair, above and below the line.
fn two_numbers(pair: &Bound<'_, PyTuple>) -> PyResult<(Integer, Integer)> {
    let numbers = whole_arguments(pair.as_any())?;
    let [above, below] = numbers.try_into().map_err(|_| wrong_pair())?;
    Ok((above, below))
}
