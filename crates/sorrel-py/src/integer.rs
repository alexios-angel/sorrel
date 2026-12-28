//! What integers can do besides the operators.

use crate::element::{Answer, PyElement, whole_argument, wrap};
use crate::numbers::write_integer;
use crate::operators::integer;
use crate::rings::Value;
use crate::work::{read_limits, run};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyInt, PyString, PyTuple};
use sorrel_int::Integer;

/// An integer of any size. `Integer(3.8)` cuts off what comes after the point.
///
/// >>> from sorrel import ZZ
/// >>> ZZ(2) ** 100
/// 1267650600228229401496703205376
/// >>> ZZ(1) / 3, ZZ(7) // 2, ZZ(7) % 2
/// (QQ(1, 3), 3, 1)
#[pyclass(name = "Integer", module = "sorrel", extends = PyElement, frozen)]
pub struct PyInteger;

/// The integer in an object of this class.
fn value<'a>(own: &'a Bound<'_, PyInteger>) -> &'a Integer {
    match &own.as_super().get().0 {
        Value::Integers(n) => &n.value,
        // Only `wrap` makes objects of this class, and it looks at the value first.
        _ => unreachable!("an integer that isn't one"),
    }
}

#[pymethods]
impl PyInteger {
    #[new]
    fn make<'py>(number: &Bound<'py, PyAny>) -> Answer<'py> {
        let py = number.py();
        if let Ok(text) = number.cast::<PyString>() {
            return wrap(py, read_text(py, text.to_str()?)?);
        }
        let whole = py.get_type::<PyInt>().call1((number,))?;
        wrap(py, integer(whole_argument(&whole)?))
    }

    /// The greatest common divisor, which is never negative.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ(12).gcd(-18)
    /// 6
    #[pyo3(signature = (other, **limits))]
    fn gcd<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, a, b) = (own.py(), value(own), whole_argument(other)?);
        wrap(py, integer(run(py, read_limits(limits)?, |limits| a.gcd_within(&b, limits))?))
    }

    /// The least common multiple, which is never negative.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ(4).lcm(6)
    /// 12
    #[pyo3(signature = (other, **limits))]
    fn lcm<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, a, b) = (own.py(), value(own), whole_argument(other)?);
        let multiple = run(py, read_limits(limits)?, |limits| {
            let divisor = a.gcd_within(&b, limits)?;
            if divisor.is_zero() {
                return Ok(divisor);
            }
            Ok(a.truncated(&divisor, limits)?.0.multiply(&b, limits)?.abs())
        })?;
        wrap(py, integer(multiple))
    }

    /// Integers s, t and g with s*a + t*b = g, the greatest common divisor.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ(12).gcdex(42)
    /// (-3, 1, 6)
    #[pyo3(signature = (other, **limits))]
    fn gcdex<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyTuple>> {
        let (py, a, b) = (own.py(), value(own), whole_argument(other)?);
        let (g, s, t) = run(py, read_limits(limits)?, |limits| a.extended_gcd(&b, limits))?;
        let parts = [s, t, g].map(|n| wrap(py, integer(n)));
        PyTuple::new(py, parts.into_iter().collect::<PyResult<Vec<_>>>()?)
    }

    /// The largest integer whose n-th power is not above this one, and whether it is a root exactly.
    /// For a negative number it is the smallest one whose power is not below.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ(1000).root(3), ZZ(1001).root(3)
    /// ((10, True), (10, False))
    #[pyo3(signature = (n, **limits))]
    fn root<'py>(
        own: &Bound<'py, Self>,
        n: u64,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<(Bound<'py, PyAny>, bool)> {
        let (py, a) = (own.py(), value(own));
        let (root, is_exact) = run(py, read_limits(limits)?, |limits| a.root(n, limits))?;
        Ok((wrap(py, integer(root))?, is_exact))
    }

    /// The primes of this number with their exponents, ascending, as `factorint` gives them.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ(5040).factor()
    /// {2: 4, 3: 2, 5: 1, 7: 1}
    #[pyo3(signature = (**limits))]
    fn factor<'py>(own: &Bound<'py, Self>, limits: Option<&Bound<'py, PyDict>>) -> Answer<'py> {
        crate::primes::factorint(own.as_any(), None, false, None, true, limits)
    }

    /// The same as `factor`, by the name that SymPy gives it.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ(45).factors()
    /// {3: 2, 5: 1}
    #[pyo3(signature = (**limits))]
    fn factors<'py>(own: &Bound<'py, Self>, limits: Option<&Bound<'py, PyDict>>) -> Answer<'py> {
        Self::factor(own, limits)
    }

    /// Whether this is the square of an integer.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ(49).is_square(), ZZ(50).is_square()
    /// (True, False)
    fn is_square(own: &Bound<'_, Self>) -> bool {
        value(own).is_square()
    }

    /// How many binary digits the size of the number has.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ(255).bit_length()
    /// 8
    fn bit_length(own: &Bound<'_, Self>) -> usize {
        value(own).bits()
    }

    /// The number itself as Python's `int`.
    #[getter]
    fn numerator<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        write_integer(own.py(), value(own))
    }
    /// Always 1.
    #[getter]
    fn denominator(_own: &Bound<'_, Self>) -> u8 {
        1
    }
    /// SymPy's name for the numerator.
    #[getter]
    fn p<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        write_integer(own.py(), value(own))
    }
    /// SymPy's name for the denominator.
    #[getter]
    fn q(_own: &Bound<'_, Self>) -> u8 {
        1
    }

    fn __index__<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        write_integer(own.py(), value(own))
    }
    fn __float__(own: &Bound<'_, Self>) -> f64 {
        value(own).to_f64()
    }
    fn __abs__<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        wrap(own.py(), integer(value(own).abs()))
    }
    fn __lshift__<'py>(own: &Bound<'py, Self>, places: usize) -> Answer<'py> {
        let (py, a) = (own.py(), value(own));
        let shifted = run(py, read_limits(None)?, |limits| a.shift_left(places, limits))?;
        wrap(py, integer(shifted))
    }
    fn __rshift__<'py>(own: &Bound<'py, Self>, places: usize) -> Answer<'py> {
        wrap(own.py(), integer(value(own) >> places))
    }
}

/// An integer from text with any number of digits. Python's `int` stops at 4300 of them.
pub fn read_text(py: Python<'_>, text: &str) -> PyResult<Value> {
    let limits = read_limits(None)?;
    Ok(integer(run(py, limits, |limits| Integer::from_text(text.trim(), limits))?))
}
