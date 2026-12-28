//! Roots, logarithms and remainders modulo a number.

use crate::element::{Answer, wrap};
use crate::errors::Failure;
use crate::numbers::write_integer;
use crate::primes::{fraction_parts, integer_argument};
use crate::rings::{Element, Listed};
use crate::work::{read_limits, run};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList, PyTuple};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::QQ;
use std::sync::Arc;

/// A fraction as one of Sorrel's own numbers, which prints as 1/2.
pub(crate) fn write_rational<'py>(py: Python<'py>, x: Fraction) -> Answer<'py> {
    wrap(py, Listed::keep(Element { ring: Arc::new(QQ), value: x }))
}

/// The numbers of a list, which may be Python's or Sorrel's own.
pub(crate) fn whole_arguments(objects: &Bound<'_, PyAny>) -> PyResult<Vec<Integer>> {
    let mut found = Vec::new();
    for object in objects.try_iter()? {
        found.push(integer_argument(&object?)?);
    }
    Ok(found)
}

/// A list of numbers for Python.
pub(crate) fn write_integers<'py>(
    py: Python<'py>,
    numbers: &[Integer],
) -> PyResult<Bound<'py, PyList>> {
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
    let (m, n) = (integer_argument(m)?, integer_argument(n)?);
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
    let (py, a, p) = (a.py(), integer_argument(a)?, integer_argument(p)?);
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
    let (py, a, n) = (a.py(), integer_argument(a)?, integer_argument(n)?);
    let work = |limits: &Limits| sorrel_prime::multiplicative_order(&a, &n, limits);
    let found = run(py, read_limits(limits)?, work)?;
    write_integer(py, &found)
}

/// The smallest number whose powers are all the numbers coprime to `p`, or nothing if there is none.
///
/// With `smallest=False` it need not be the smallest one, and it is the one that SymPy gives.
///
/// >>> from sorrel import primitive_root
/// >>> primitive_root(19), primitive_root(21) is None
/// (2, True)
/// >>> primitive_root(50), primitive_root(50, smallest=False)
/// (3, 27)
#[pyfunction]
#[pyo3(signature = (p, smallest=true, **limits))]
pub fn primitive_root<'py>(
    p: &Bound<'py, PyAny>,
    smallest: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, p) = (p.py(), integer_argument(p)?);
    if p <= Integer::ONE {
        return Err(PyValueError::new_err("p should be an integer greater than 1"));
    }
    let found = run(py, read_limits(limits)?, |limits| match smallest || p <= 4 {
        true => sorrel_prime::primitive_root(&p, limits),
        false => sympy_root(&p, limits),
    })?;
    match found {
        Some(root) => write_integer(py, &root),
        None => Ok(py.None().into_bound(py)),
    }
}

/// The root that SymPy gives with `smallest=False`, for a p above 4 that has one: a power q^e of an
/// odd prime, or twice one. The smallest root g modulo q is a root modulo q^e when it is one modulo
/// q^2, and otherwise g + q is. Modulo twice q^e, the odd one of that and that plus q^e is a root.
fn sympy_root(p: &Integer, limits: &Limits) -> Result<Option<Integer>> {
    if sorrel_prime::primitive_root(p, limits)?.is_none() {
        return Ok(None);
    }
    let odd = if p.is_even() { p >> 1 } else { p.clone() };
    let (q, exponent) = sorrel_prime::perfect_power(&odd, limits)?.unwrap_or((odd.clone(), 1));
    let no_root = || Error::invalid(format!("{q} is no prime, although {p} has a primitive root"));
    let mut root = sorrel_prime::primitive_root(&q, limits)?.ok_or_else(no_root)?;
    if exponent > 1 && !sorrel_prime::is_primitive_root(&root, &(&q * &q), limits)? {
        root += &q;
    }
    Ok(Some(if p.is_even() && root.is_even() { root + odd } else { root }))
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
    let (py, a, p) = (a.py(), integer_argument(a)?, integer_argument(p)?);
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
    let (py, a, p) = (a.py(), integer_argument(a)?, integer_argument(p)?);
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
    let (py, a, p) = (a.py(), integer_argument(a)?, integer_argument(p)?);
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
    let (py, a, p) = (a.py(), integer_argument(a)?, integer_argument(p)?);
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
    let (py, p) = (p.py(), integer_argument(p)?);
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
    let (py, n, a) = (n.py(), integer_argument(n)?, integer_argument(a)?);
    let b = integer_argument(b)?;
    let work = |limits: &Limits| sorrel_prime::discrete_log(&n, &a, &b, limits);
    let found = run(py, read_limits(limits)?, work)?;
    write_integer(py, &found)
}

/// The number c with a times c equal to 1 modulo `m`, which has the sign of `m`. Fractions have
/// their usual inverse.
///
/// >>> from fractions import Fraction
/// >>> from sorrel import mod_inverse
/// >>> mod_inverse(3, 11), mod_inverse(-3, 11), mod_inverse(Fraction(2, 7), Fraction(5, 2))
/// (4, 7, QQ(7, 2))
#[pyfunction]
#[pyo3(signature = (a, m))]
pub fn mod_inverse<'py>(a: &Bound<'py, PyAny>, m: &Bound<'py, PyAny>) -> Answer<'py> {
    let no_inverse =
        || Err(PyValueError::new_err(format!("inverse of {a} mod {m} does not exist")));
    let (py, (a, a_below), (m, m_below)) = (a.py(), fraction_parts(a)?, fraction_parts(m)?);
    if !a_below.is_one() || !m_below.is_one() {
        // Every number but zero has an inverse among the fractions, whatever is taken from it.
        return match m > m_below && !a.is_zero() {
            true => write_rational(py, Fraction::new(a_below, a).map_err(Failure)?),
            false => no_inverse(),
        };
    }
    if m.abs().is_one() {
        return no_inverse();
    }
    let Ok(found) = a.inverse_mod(&m) else { return no_inverse() };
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
