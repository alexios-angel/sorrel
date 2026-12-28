//! What fractions can do besides the operators.

use crate::element::{Answer, PyElement, wrap};
use crate::numbers::write_integer;
use crate::operators::integer;
use crate::rings::{Element, Listed, Value};
use pyo3::prelude::*;
use sorrel_int::{Fraction, Integer};
use sorrel_ring::QQ;
use std::sync::Arc;

/// A fraction of two integers.
///
/// >>> from sorrel import QQ
/// >>> QQ(1, 2) + QQ(1, 3)
/// QQ(5, 6)
/// >>> print(QQ(5, 6))
/// 5/6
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

#[pymethods]
impl PyRational {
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
