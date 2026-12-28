//! What the operators do with values from any two rings.

use crate::convert::{Convert, common, convert, with_quotients};
use crate::errors::Failure;
use crate::rings::{AnyRing, Element, Listed, Value, each, each_poly, each_several};
use crate::work::run_if_long;
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use sorrel_base::Error;
use sorrel_int::Integer;
use sorrel_poly::PolyDivisor;
use sorrel_ring::{QQ, Ring, ZZ};
use std::cmp::Ordering;
use std::sync::Arc;

/// From this many steps on, about ten microseconds, other threads of Python may run meanwhile.
const LONG: usize = 1 << 13;

#[derive(Clone, Copy, PartialEq)]
pub enum Operation {
    Add,
    Subtract,
    Multiply,
    Divide,
}

/// The ring that a value is from.
pub fn ring_of(value: &Value) -> AnyRing {
    each!(Value, value, a => Listed::any(Arc::clone(&a.ring)))
}

/// An integer as a value.
pub fn integer(n: Integer) -> Value {
    Listed::keep(Element { ring: Arc::new(ZZ), value: n })
}

/// The second value, if it is from the same ring as the first one.
fn from_same_ring<'b, R: Listed>(a: &Element<R>, b: &'b Value) -> Option<&'b R::Element> {
    let b = R::find(b)?;
    (Arc::ptr_eq(&a.ring, &b.ring) || *a.ring == *b.ring).then_some(&b.value)
}

/// Both values in the smallest ring that both get to by themselves.
pub fn move_together(a: &Value, b: &Value) -> PyResult<[Value; 2]> {
    let ring = common(&ring_of(a), &ring_of(b)).map_err(Failure)?;
    Ok([convert(a, &ring).map_err(Failure)?, convert(b, &ring).map_err(Failure)?])
}

/// `a + b` and the like. A quotient of integers is a fraction.
pub fn operate(py: Python<'_>, operation: Operation, a: &Value, b: &Value) -> PyResult<Value> {
    let is_whole =
        matches!(a, Value::Integers(_) | Value::IntegerPolys(_) | Value::IntegerSeveral(_));
    if !(is_whole && operation == Operation::Divide) {
        let answer = each!(Value, a, a => {
            from_same_ring(a, b).map(|b| apply(py, operation, a, b))
        });
        if let Some(answer) = answer {
            return answer;
        }
    }
    let mut ring = common(&ring_of(a), &ring_of(b)).map_err(Failure)?;
    if operation == Operation::Divide {
        ring = with_quotients(&ring).map_err(Failure)?;
    }
    let [a, b] = [convert(a, &ring), convert(b, &ring)];
    operate(py, operation, &a.map_err(Failure)?, &b.map_err(Failure)?)
}

fn apply<R: Convert>(
    py: Python<'_>,
    operation: Operation,
    a: &Element<R>,
    b: &R::Element,
) -> PyResult<Value> {
    let ring = &*a.ring;
    let is_long = || ring.words(&a.value).saturating_mul(ring.words(b)) > LONG;
    let value = match operation {
        Operation::Add => ring.add(&a.value, b),
        Operation::Subtract => ring.sub(&a.value, b),
        Operation::Multiply => {
            run_if_long(py, is_long(), |limits| ring.mul_within(&a.value, b, limits))?
        }
        Operation::Divide => {
            run_if_long(py, is_long(), |limits| ring.divide_within(&a.value, b, limits))?
        }
    };
    Ok(a.with(value))
}

/// Whether two values are the same in a ring that both get to by themselves.
pub fn is_equal(a: &Value, b: &Value) -> bool {
    let answer = each!(Value, a, a => from_same_ring(a, b).map(|b| a.value == *b));
    answer.unwrap_or_else(|| move_together(a, b).is_ok_and(|[a, b]| is_equal(&a, &b)))
}

/// Which value is larger. Only integers and fractions have an order.
pub fn order(a: &Value, b: &Value) -> PyResult<Ordering> {
    if let (Value::Integers(a), Value::Integers(b)) = (a, b) {
        return Ok(a.value.cmp(&b.value));
    }
    let numbers = Listed::any(Arc::new(QQ));
    let is_number = |value| matches!(value, &Value::Integers(_) | &Value::Rationals(_));
    if is_number(a) && is_number(b) {
        let [a, b] = [convert(a, &numbers), convert(b, &numbers)].map(|x| x.map_err(Failure));
        if let (Value::Rationals(a), Value::Rationals(b)) = (a?, b?) {
            return Ok(a.value.cmp(&b.value));
        }
    }
    let ring = if is_number(a) { ring_of(b) } else { ring_of(a) };
    let name = each!(AnyRing, &ring, ring => ring.code());
    Err(PyTypeError::new_err(format!("the elements of {name} have no order")))
}

/// `a` to a power. A negative one needs an inverse.
pub fn power(py: Python<'_>, a: &Value, exponent: &Integer) -> PyResult<Value> {
    if exponent.is_negative() {
        let one = each!(Value, a, a => a.with(a.ring.one()));
        let inverse = operate(py, Operation::Divide, &one, a)?;
        return power(py, &inverse, &-exponent);
    }
    each!(Value, a, a => {
        let is_long = a.ring.words(&a.value) > 4 || exponent.bits() > 6;
        let value = run_if_long(py, is_long, |limits| a.ring.power_long(&a.value, exponent, limits))?;
        Ok(a.with(value))
    })
}

/// `a` to a power modulo `m`, for integers and for polynomials.
pub fn power_modulo(py: Python<'_>, a: &Value, exponent: &Integer, m: &Value) -> PyResult<Value> {
    let [a, m] = move_together(a, m)?;
    if let (Value::Integers(a), Value::Integers(m)) = (&a, &m) {
        let power = run_if_long(py, a.ring.words(&m.value) > 4, |limits| {
            a.value.power_mod(exponent, &m.value, limits)
        })?;
        // The answer has the sign of the modulus, as Python wants it.
        let is_below = m.value.is_negative() && !power.is_zero();
        return Ok(integer(if is_below { power + &m.value } else { power }));
    }
    each_poly!(Value, &a, a => {
        let m = from_same_ring(a, &m).ok_or_else(|| PyTypeError::new_err("not a polynomial"))?;
        let value = run_if_long(py, true, |limits| {
            PolyDivisor::new(&a.ring, m, 2 * m.len(), limits)?.power(&a.ring, &a.value, exponent, limits)
        })?;
        Ok(a.with(value))
    }, each_several!(Value, &a, a => {
        let ring = a.ring.code();
        Err(Failure(Error::unsupported(format!("powers modulo a polynomial in {ring}"))).into())
    }, Err(PyTypeError::new_err("a power modulo something needs integers or polynomials"))))
}

/// Quotient and remainder. For integers and fractions the quotient is rounded down, as Python does it.
pub fn div_rem(py: Python<'_>, a: &Value, b: &Value) -> PyResult<[Value; 2]> {
    let [a, b] = move_together(a, b)?;
    match (&a, &b) {
        (Value::Integers(a), Value::Integers(b)) => {
            let is_long = a.ring.words(&a.value).saturating_mul(a.ring.words(&b.value)) > LONG;
            let parts = run_if_long(py, is_long, |limits| a.value.div_rem_within(&b.value, limits));
            parts.map(|(quotient, rest)| [integer(quotient), integer(rest)])
        }
        (Value::Rationals(a), Value::Rationals(b)) => {
            let quotient = a.value.divide(&b.value).map_err(Failure)?.floor();
            let rest = &a.value - &(&QQ.integer(&quotient) * &b.value);
            Ok([integer(quotient), a.with(rest)])
        }
        _ => div_rem_polys(py, &a, &b),
    }
}

fn div_rem_polys(py: Python<'_>, a: &Value, b: &Value) -> PyResult<[Value; 2]> {
    let refuse = || {
        let name = each!(AnyRing, &ring_of(a), ring => ring.code());
        PyTypeError::new_err(format!("{name} has no division with remainder. Write a / b instead"))
    };
    if let Value::IntegerPolys(b) = b
        && b.value.last().is_some_and(|top| top.abs() != Integer::ONE)
    {
        let ring = with_quotients(&ring_of(a)).map_err(Failure)?;
        let name = each!(AnyRing, &ring, ring => ring.code());
        let why = "over ZZ this needs a divisor whose leading coefficient is 1 or -1";
        return Err(PyValueError::new_err(format!("{why}. Move to {name} for fractions")));
    }
    each_poly!(Value, a, a => {
        let b = from_same_ring(a, b).ok_or_else(refuse)?;
        let is_long = a.value.len().saturating_mul(b.len()) > LONG;
        let (quotient, rest) =
            run_if_long(py, is_long, |limits| a.ring.div_rem_by_unit(&a.value, b, limits))?;
        Ok([a.with(quotient), a.with(rest)])
    }, each_several!(Value, a, a => {
        let b = from_same_ring(a, b).ok_or_else(refuse)?;
        let is_long = a.value.len().saturating_mul(b.len()) > LONG;
        let (quotient, rest) =
            run_if_long(py, is_long, |limits| a.ring.div_rem(&a.value, b, limits))?;
        Ok([a.with(quotient), a.with(rest)])
    }, Err(refuse())))
}
