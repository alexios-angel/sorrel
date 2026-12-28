//! What fractions can do besides the operators.

use crate::element::{Answer, PyElement, wrap};
use crate::errors::Failure;
use crate::expression::{read_expr, wrap_expr};
use crate::numbers::{fraction_type, write_fraction, write_integer};
use crate::operators::integer;
use crate::rings::{Element, Listed, Value};
use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use pyo3::types::PyString;
use sorrel_base::Limits;
use sorrel_expr::{Expr, Names};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::QQ;
use std::sync::Arc;

/// A fraction of two integers.
///
/// It comes from two numbers, from text, or from a rounded number, whose exact value it takes.
///
/// >>> from sorrel import QQ, Rational
/// >>> QQ(1, 2) + QQ(1, 3)
/// QQ(5, 6)
/// >>> print(QQ(5, 6))
/// 5/6
/// >>> Rational("0.2"), Rational(0.2).limit_denominator(1000), Rational(4, 2)
/// (QQ(1, 5), QQ(1, 5), 2)
#[pyclass(name = "Rational", module = "sorrel", extends = PyElement, frozen)]
pub struct PyRational;

/// The fraction in an object of this class.
fn value<'a>(own: &'a Bound<'_, PyRational>) -> &'a Fraction {
    match &own.as_super().get().0 {
        Value::Rationals(x) => &x.value,
        // Only `wrap` makes objects of this class, and it looks at the value first.
        _ => unreachable!("a fraction that isn't one"),
    }
}

/// Any exact number, a rounded one, or a number as text.
fn read_number(object: &Bound<'_, PyAny>) -> PyResult<Fraction> {
    let wrong = || PyTypeError::new_err(format!("invalid input: {object}"));
    if let Ok(text) = object.cast::<PyString>() {
        let (meaning, limits) = (|_: &str| None, Limits::none());
        let names = Names { meaning: &meaning, decimals_are_exact: true, limits: &limits };
        let expr = Expr::read_with(text.to_str()?, &names).map_err(Failure)?;
        return expr.as_number().cloned().ok_or_else(wrong);
    }
    match read_expr(object) {
        Ok(expr) => expr.as_ref().and_then(Expr::as_number).cloned().ok_or_else(wrong),
        Err(_) => {
            let exact = fraction_type(object.py())?.call1((object,))?;
            read_expr(&exact)?.as_ref().and_then(Expr::as_number).cloned().ok_or_else(wrong)
        }
    }
}

#[pymethods]
impl PyRational {
    #[new]
    #[pyo3(signature = (p, q=None))]
    fn make<'py>(p: &Bound<'py, PyAny>, q: Option<&Bound<'py, PyAny>>) -> Answer<'py> {
        let mut number = read_number(p)?;
        if let Some(q) = q {
            number = number.divide(&read_number(q)?).map_err(Failure)?;
        }
        wrap_expr(p.py(), Expr::number(number))
    }

    /// The nearest fraction whose denominator isn't larger than this.
    ///
    /// >>> from sorrel import QQ
    /// >>> QQ(314159, 100000).limit_denominator(200)
    /// QQ(355, 113)
    #[pyo3(signature = (max_denominator=1_000_000))]
    fn limit_denominator<'py>(own: &Bound<'py, Self>, max_denominator: u64) -> Answer<'py> {
        let fraction = write_fraction(own.py(), value(own))?;
        let near = fraction.call_method1("limit_denominator", (max_denominator,))?;
        wrap_expr(own.py(), Expr::number(read_number(&near)?))
    }

    /// The number above the line, as Python's `int`.
    ///
    /// >>> from sorrel import QQ
    /// >>> QQ(6, -4).numerator, QQ(6, -4).denominator
    /// (-3, 2)
    #[getter]
    fn numerator<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        write_integer(own.py(), value(own).numerator())
    }
    /// The number below the line, which is above zero, as Python's `int`.
    #[getter]
    fn denominator<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        write_integer(own.py(), value(own).denominator())
    }

    /// SymPy's name for the numerator.
    #[getter]
    fn p<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        Self::numerator(own)
    }
    /// SymPy's name for the denominator.
    #[getter]
    fn q<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        Self::denominator(own)
    }

    fn __float__(own: &Bound<'_, Self>) -> f64 {
        value(own).to_f64()
    }
    fn __abs__<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        let value = value(own).abs();
        wrap(own.py(), Listed::keep(Element { ring: Arc::new(QQ), value }))
    }
    fn __floor__<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        wrap(own.py(), integer(value(own).floor()))
    }
    fn __ceil__<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        wrap(own.py(), integer(-(-value(own).clone()).floor()))
    }
    fn __trunc__<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        let size: Integer = value(own).abs().floor();
        wrap(own.py(), integer(if value(own).is_negative() { -size } else { size }))
    }
}
