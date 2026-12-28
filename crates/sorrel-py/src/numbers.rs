//! Python's own numbers, on their way in and out.

use crate::errors::Failure;
use crate::rings::{Element, Listed, Value};
use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use pyo3::types::{PyBytes, PyComplex, PyFloat, PyInt};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::{QQ, ZZ};
use std::sync::Arc;

/// An `int`, or something that is one exactly, such as a whole number from NumPy.
pub fn read_integer(object: &Bound<'_, PyAny>) -> PyResult<Option<Integer>> {
    if !object.is_instance_of::<PyInt>() {
        let is_whole = !is_array(object)? && object.hasattr("__index__")?;
        return if is_whole { read_integer(&object.call_method0("__index__")?) } else { Ok(None) };
    }
    if let Ok(small) = object.extract::<i64>() {
        return Ok(Some(small.into()));
    }
    let bits: usize = object.call_method0("bit_length")?.extract()?;
    let size = object.call_method0("__abs__")?;
    let bytes = size.call_method1("to_bytes", (bits.div_ceil(8), "little"))?;
    let digits: Vec<u64> = bytes.cast::<PyBytes>()?.as_bytes().chunks(8).map(digit).collect();
    Ok(Some(Integer::from_digits(object.lt(0)?, &digits)))
}

fn digit(bytes: &[u8]) -> u64 {
    bytes.iter().rev().fold(0, |digit, &byte| digit << 8 | u64::from(byte))
}

/// An array decides by itself what to do with a number, entry by entry.
fn is_array(object: &Bound<'_, PyAny>) -> PyResult<bool> {
    Ok(object.hasattr("ndim")? && !object.getattr("ndim")?.eq(0)?)
}

/// A number of Python as a value: an integer or a fraction. Rounded numbers are refused, and anything
/// that isn't a number is nothing.
pub fn read(object: &Bound<'_, PyAny>) -> PyResult<Option<Value>> {
    if let Some(n) = read_integer(object)? {
        return Ok(Some(Listed::keep(Element { ring: Arc::new(ZZ), value: n })));
    }
    if object.is_instance(&fraction_type(object.py())?)? {
        let part = |name| read_integer(&object.getattr(name)?);
        if let (Some(above), Some(below)) = (part("numerator")?, part("denominator")?) {
            let value = Fraction::new(above, below).map_err(Failure)?;
            return Ok(Some(Listed::keep(Element { ring: Arc::new(QQ), value })));
        }
    }
    refuse_rounded(object)?;
    Ok(None)
}

/// Python's class for fractions.
pub fn fraction_type(py: Python<'_>) -> PyResult<Bound<'_, PyAny>> {
    py.import("fractions")?.getattr("Fraction")
}

/// An error for a rounded number, with a hint how to write an exact one.
fn refuse_rounded(object: &Bound<'_, PyAny>) -> PyResult<()> {
    let is_rounded = object.is_instance_of::<PyFloat>()
        || object.is_instance_of::<PyComplex>()
        || (object.hasattr("__float__")? && !is_array(object)?);
    if !is_rounded {
        return Ok(());
    }
    let near = object.extract::<f64>().ok().filter(|x| x.is_finite());
    let hint = near.map(|x| nearest(object.py(), x)).transpose()?;
    let hint = hint.unwrap_or_else(|| "a fraction such as QQ(1, 2)".into());
    let why = format!("{object} is a rounded number, and Sorrel is exact. Write {hint} instead");
    Err(PyTypeError::new_err(why))
}

/// The simple fraction that somebody most likely meant.
fn nearest(py: Python<'_>, x: f64) -> PyResult<String> {
    let fraction = fraction_type(py)?.call1((x,))?.call_method1("limit_denominator", (1000,))?;
    let (above, below) = (fraction.getattr("numerator")?, fraction.getattr("denominator")?);
    Ok(if below.eq(1)? { above.to_string() } else { format!("QQ({above}, {below})") })
}

/// An `int` with this value.
pub fn write_integer<'py>(py: Python<'py>, n: &Integer) -> PyResult<Bound<'py, PyAny>> {
    if let Some(small) = n.to_i64() {
        return Ok(small.into_pyobject(py)?.into_any());
    }
    let bytes: Vec<u8> =
        n.with_digits(|_, digits| digits.iter().flat_map(|digit| digit.to_le_bytes()).collect());
    let bytes = PyBytes::new(py, &bytes);
    let size = py.get_type::<PyInt>().call_method1("from_bytes", (bytes, "little"))?;
    if n.is_negative() { size.neg() } else { Ok(size) }
}

/// A `Fraction` with this value.
pub fn write_fraction<'py>(py: Python<'py>, x: &Fraction) -> PyResult<Bound<'py, PyAny>> {
    let parts = (write_integer(py, x.numerator())?, write_integer(py, x.denominator())?);
    fraction_type(py)?.call1(parts)
}
