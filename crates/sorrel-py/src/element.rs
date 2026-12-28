//! The class for elements of all rings, with every operator.

use crate::convert::{Convert, Plain, to_expression};
use crate::errors::Failure;
use crate::expression::{PyExpr, root};
use crate::integer::PyInteger;
use crate::numbers::{self, read_integer, write_fraction, write_integer};
use crate::operators::{self, Operation, operate, ring_of};
use crate::polynomial::PyPolynomial;
use crate::rational::PyRational;
use crate::ring::PyRing;
use crate::rings::{Value, each, each_poly, each_several};
use crate::several::PyMPolynomial;
use pyo3::basic::CompareOp;
use pyo3::exceptions::{PyAttributeError, PyTypeError};
use pyo3::prelude::*;
use sorrel_base::Error;
use sorrel_int::Integer;
use sorrel_ring::Ring;

/// What a method gives to Python.
pub type Answer<'py> = PyResult<Bound<'py, PyAny>>;

/// An element of a ring, such as a number modulo 7.
///
/// The operators work with other elements and with Python's own exact numbers. Rounded numbers are
/// refused.
///
/// >>> from sorrel import GF
/// >>> a = GF(7)(3)
/// >>> a + 5, 2 * a, a / 2, a ** -1
/// (GF(7)(1), GF(7)(6), GF(7)(5), GF(7)(5))
#[pyclass(name = "Element", module = "sorrel", subclass, frozen)]
pub struct PyElement(pub Value);

/// The Python object for a value. Numbers and polynomials have classes of their own.
pub fn wrap(py: Python<'_>, value: Value) -> Answer<'_> {
    let is_integer = matches!(value, Value::Integers(_));
    let is_rational = matches!(value, Value::Rationals(_));
    let is_polynomial = each_poly!(Value, &value, _a => true, false);
    let has_several_variables = each_several!(Value, &value, _a => true, false);
    let element = PyClassInitializer::from(PyElement(value));
    Ok(if is_integer {
        Bound::new(py, element.add_subclass(PyInteger))?.into_any()
    } else if is_rational {
        Bound::new(py, element.add_subclass(PyRational))?.into_any()
    } else if is_polynomial {
        Bound::new(py, element.add_subclass(PyPolynomial))?.into_any()
    } else if has_several_variables {
        Bound::new(py, element.add_subclass(PyMPolynomial))?.into_any()
    } else {
        Bound::new(py, element)?.into_any()
    })
}

/// Does something with the value of an object. The answer is nothing if the object isn't a number.
pub fn with_value<T>(
    object: &Bound<'_, PyAny>,
    action: impl FnOnce(&Value) -> PyResult<T>,
) -> PyResult<Option<T>> {
    if let Ok(element) = object.cast::<PyElement>() {
        return action(&element.get().0).map(Some);
    }
    if object.is_instance_of::<PyExpr>() {
        return Ok(None);
    }
    numbers::read(object)?.as_ref().map(action).transpose()
}

/// The value of an object that has to be a number or a polynomial.
pub fn read_value(object: &Bound<'_, PyAny>) -> PyResult<Value> {
    let value = with_value(object, |value| Ok(value.clone()))?;
    value.ok_or_else(|| PyTypeError::new_err(format!("{object} is not a number")))
}

/// An argument that has to be an integer.
pub fn whole_argument(object: &Bound<'_, PyAny>) -> PyResult<Integer> {
    if let Some(n) = read_integer(object)? {
        return Ok(n);
    }
    let number = with_value(object, |value| Ok(each!(Value, value, a => a.ring.number(&a.value))))?;
    match number {
        Some(Ok(Plain::Fraction(x))) if x.to_integer().is_some() => Ok(x.floor()),
        _ => Err(PyTypeError::new_err(format!("{} is not an integer", object.repr()?))),
    }
}

/// A power, or `NotImplemented` when the exponent is an expression, which knows better what to do.
fn power_of<'py>(base: &Value, exponent: &Bound<'py, PyAny>) -> Answer<'py> {
    let py = exponent.py();
    if exponent.is_instance_of::<PyExpr>() {
        return Ok(py.NotImplemented().into_bound(py));
    }
    let fraction = |value: &Value| match value {
        Value::Rationals(x) if x.value.to_integer().is_none() => Ok(Some(x.value.clone())),
        _ => Ok(None),
    };
    let Some(fraction) = with_value(exponent, fraction)?.flatten() else {
        return wrap(py, operators::power(py, base, &whole_argument(exponent)?)?);
    };
    match to_expression(base) {
        Some(base) => root(py, &base, &fraction),
        None => {
            let ring = each!(Value, base, a => a.ring.code());
            let what = format!("the exponent {fraction} for an element of {ring}");
            Err(Failure(Error::unsupported(what)).into())
        }
    }
}

/// The answer, or `NotImplemented`, so that Python asks the other object.
fn or_ask_other<'py>(py: Python<'py>, answer: Option<Bound<'py, PyAny>>) -> Bound<'py, PyAny> {
    answer.unwrap_or_else(|| py.NotImplemented().into_bound(py))
}

/// Which part of a division with remainder is wanted.
enum Part {
    Quotient,
    Rest,
    Both,
}

impl PyElement {
    /// The answer of an operator. This element is on the right if Python asked the other object first.
    fn operate<'py>(
        &self,
        operation: Operation,
        other: &Bound<'py, PyAny>,
        is_on_the_right: bool,
    ) -> Answer<'py> {
        let py = other.py();
        let answer = with_value(other, |other| {
            let (a, b) = if is_on_the_right { (other, &self.0) } else { (&self.0, other) };
            wrap(py, operate(py, operation, a, b)?)
        });
        Ok(or_ask_other(py, answer?))
    }

    fn div_rem<'py>(
        &self,
        part: &Part,
        other: &Bound<'py, PyAny>,
        is_on_the_right: bool,
    ) -> Answer<'py> {
        let py = other.py();
        let answer = with_value(other, |other| {
            let (a, b) = if is_on_the_right { (other, &self.0) } else { (&self.0, other) };
            let [quotient, rest] = operators::div_rem(py, a, b)?;
            Ok(match part {
                Part::Quotient => wrap(py, quotient)?,
                Part::Rest => wrap(py, rest)?,
                Part::Both => (wrap(py, quotient)?, wrap(py, rest)?).into_pyobject(py)?.into_any(),
            })
        });
        Ok(or_ask_other(py, answer?))
    }
}

pub fn no_exclusive_or<T>() -> PyResult<T> {
    Err(PyTypeError::new_err("^ is not a power in Python. Write a ** b instead"))
}

#[pymethods]
impl PyElement {
    /// The ring that this is an element of.
    ///
    /// >>> from sorrel import GF
    /// >>> GF(7)(3).ring
    /// GF(7)
    #[getter]
    fn ring(&self) -> PyRing {
        PyRing(ring_of(&self.0))
    }

    /// The same element in a simpler ring.
    ///
    /// That is an integer for a number modulo n, and a polynomial for an element of a field with p**k
    /// elements.
    ///
    /// >>> from sorrel import GF
    /// >>> GF(7)(10).lift(), GF(5, 2)([1, 2]).lift()
    /// (3, 2*a + 1)
    fn lift<'py>(&self, py: Python<'py>) -> Answer<'py> {
        wrap(py, each!(Value, &self.0, a => a.ring.lift(&a.value)).map_err(Failure)?)
    }

    /// Integers and fractions can do everything that expressions can.
    fn __getattr__<'py>(own: &Bound<'py, Self>, name: &str) -> Answer<'py> {
        match to_expression(&own.get().0) {
            Some(number) if !name.starts_with('_') => {
                Bound::new(own.py(), PyExpr(number))?.getattr(name)
            }
            _ => {
                let class = own.get_type().name()?;
                Err(PyAttributeError::new_err(format!("{class} has no attribute {name:?}")))
            }
        }
    }

    fn __add__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(Operation::Add, other, false)
    }
    fn __radd__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(Operation::Add, other, true)
    }
    fn __sub__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(Operation::Subtract, other, false)
    }
    fn __rsub__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(Operation::Subtract, other, true)
    }
    fn __mul__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(Operation::Multiply, other, false)
    }
    fn __rmul__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(Operation::Multiply, other, true)
    }
    fn __truediv__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(Operation::Divide, other, false)
    }
    fn __rtruediv__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(Operation::Divide, other, true)
    }
    fn __floordiv__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.div_rem(&Part::Quotient, other, false)
    }
    fn __rfloordiv__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.div_rem(&Part::Quotient, other, true)
    }
    fn __mod__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.div_rem(&Part::Rest, other, false)
    }
    fn __rmod__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.div_rem(&Part::Rest, other, true)
    }
    fn __divmod__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.div_rem(&Part::Both, other, false)
    }
    fn __rdivmod__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.div_rem(&Part::Both, other, true)
    }

    fn __pow__<'py>(
        &self,
        power: &Bound<'py, PyAny>,
        modulus: Option<&Bound<'py, PyAny>>,
    ) -> Answer<'py> {
        let py = power.py();
        let Some(modulus) = modulus else { return power_of(&self.0, power) };
        let power = whole_argument(power)?;
        let answer = with_value(modulus, |modulus| {
            wrap(py, operators::power_modulo(py, &self.0, &power, modulus)?)
        });
        Ok(or_ask_other(py, answer?))
    }
    fn __rpow__<'py>(
        own: &Bound<'py, Self>,
        base: &Bound<'py, PyAny>,
        _modulus: Option<&Bound<'py, PyAny>>,
    ) -> Answer<'py> {
        let answer = with_value(base, |base| power_of(base, own.as_any()))?;
        Ok(or_ask_other(base.py(), answer))
    }

    fn __xor__(&self, _other: &Bound<'_, PyAny>) -> PyResult<()> {
        no_exclusive_or()
    }
    fn __rxor__(&self, _other: &Bound<'_, PyAny>) -> PyResult<()> {
        no_exclusive_or()
    }

    fn __neg__<'py>(&self, py: Python<'py>) -> Answer<'py> {
        wrap(py, each!(Value, &self.0, a => a.with(a.ring.negate(&a.value))))
    }
    fn __pos__(own: Bound<'_, Self>) -> Bound<'_, Self> {
        own
    }
    fn __bool__(&self) -> bool {
        !each!(Value, &self.0, a => a.ring.is_zero(&a.value))
    }

    fn __richcmp__<'py>(&self, other: &Bound<'py, PyAny>, sign: CompareOp) -> Answer<'py> {
        let py = other.py();
        let answer = with_value(other, |other| match sign {
            CompareOp::Eq => Ok(operators::is_equal(&self.0, other)),
            CompareOp::Ne => Ok(!operators::is_equal(&self.0, other)),
            _ => Ok(sign.matches(operators::order(&self.0, other)?)),
        });
        let answer = match (answer, sign) {
            // A rounded number is never the same as an exact one.
            (Err(error), CompareOp::Eq | CompareOp::Ne)
                if error.is_instance_of::<PyTypeError>(py) =>
            {
                Some(matches!(sign, CompareOp::Ne))
            }
            (answer, _) => answer?,
        };
        let answer = answer.map(|answer| answer.into_pyobject(py).map(|x| x.to_owned().into_any()));
        Ok(or_ask_other(py, answer.transpose()?))
    }

    /// Equal values have the same hash, and so do Python's own numbers.
    fn __hash__(&self, py: Python<'_>) -> PyResult<isize> {
        match each!(Value, &self.0, a => a.ring.number(&a.value)) {
            Ok(Plain::Integer(n) | Plain::Residue(n, _)) => write_integer(py, &n)?.hash(),
            Ok(Plain::Fraction(x)) => write_fraction(py, &x)?.hash(),
            Err(_) => self.__str__().into_pyobject(py)?.hash(),
        }
    }

    fn __int__<'py>(&self, py: Python<'py>) -> Answer<'py> {
        match each!(Value, &self.0, a => a.ring.number(&a.value)).map_err(Failure)? {
            Plain::Integer(n) | Plain::Residue(n, _) => write_integer(py, &n),
            // Towards zero, as Python does it.
            Plain::Fraction(x) if x.is_negative() => write_integer(py, &-x.abs().floor()),
            Plain::Fraction(x) => write_integer(py, &x.floor()),
        }
    }

    fn __str__(&self) -> String {
        each!(Value, &self.0, a => a.ring.text(&a.value))
    }
    fn __repr__(&self) -> String {
        each!(Value, &self.0, a => a.ring.show_element(&a.value))
    }
}
