//! What polynomials can do besides the operators.

use crate::convert::{Convert, Numbers, common, convert, with_quotients};
use crate::element::{Answer, PyElement, read_value, with_value, wrap};
use crate::errors::Failure;
use crate::factor::{self, Factors, PyFactorization};
use crate::numbers::write_integer;
use crate::one_variable;
use crate::operators::{move_together, ring_of};
use crate::ring::{element, elements};
use crate::rings::{Element, Listed, Value, Variables, each, each_poly};
use crate::several::{PyMPolynomial, with_terms};
use crate::work::{read_limits, run};
use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyIterator, PyList, PyString, PyTuple};
use sorrel_base::{Error, Limits, Result};
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{
    EuclideanDomain, Integers, LongPrimeField, LongResiduesModN, PrimeField, Rationals,
    ResiduesModN, Ring, ZZ, common_denominator,
};
use std::sync::Arc;

/// What only some rings can do with polynomials. The versions here refuse by name.
pub trait Divisors: Numbers {
    fn gcd(
        ring: &PolyRing<Self>,
        _: &Poly<Self>,
        _: &Poly<Self>,
        _: &Limits,
    ) -> Result<Poly<Self>> {
        Err(refusal(ring, "common divisors"))
    }
    /// s, t and g with s*a + t*b = g.
    fn gcdex(
        ring: &PolyRing<Self>,
        _: &Poly<Self>,
        _: &Poly<Self>,
        _: &Limits,
    ) -> Result<[Poly<Self>; 3]> {
        Err(refusal(ring, "the extended algorithm of Euclid"))
    }
    fn resultant(
        ring: &PolyRing<Self>,
        _: &Poly<Self>,
        _: &Poly<Self>,
        _: &Limits,
    ) -> Result<Self::Element> {
        Err(refusal(ring, "resultants"))
    }
    fn discriminant(ring: &PolyRing<Self>, _: &Poly<Self>, _: &Limits) -> Result<Self::Element> {
        Err(refusal(ring, "discriminants"))
    }
    /// The content, and the polynomial divided by it.
    fn primitive(ring: &PolyRing<Self>, _: &Poly<Self>) -> Result<(Self::Element, Poly<Self>)> {
        Err(refusal(ring, "the content of a polynomial"))
    }
}

pub fn refusal<R: Numbers>(ring: &PolyRing<R>, what: &str) -> Error {
    Error::unsupported(format!("{what} in {}[{:?}]", ring.base().name(), ring.variable()))
}

impl Divisors for ResiduesModN {}
impl Divisors for LongResiduesModN {}

macro_rules! by_coefficients {
    () => {
        fn gcd(
            ring: &PolyRing<Self>,
            a: &Poly<Self>,
            b: &Poly<Self>,
            limits: &Limits,
        ) -> Result<Poly<Self>> {
            ring.gcd(a, b, limits)
        }
        fn resultant(
            ring: &PolyRing<Self>,
            a: &Poly<Self>,
            b: &Poly<Self>,
            limits: &Limits,
        ) -> Result<Self::Element> {
            ring.resultant(a, b, limits)
        }
        fn discriminant(
            ring: &PolyRing<Self>,
            f: &Poly<Self>,
            limits: &Limits,
        ) -> Result<Self::Element> {
            ring.discriminant(f, limits)
        }
    };
}

macro_rules! by_euclid {
    () => {
        fn gcdex(
            ring: &PolyRing<Self>,
            a: &Poly<Self>,
            b: &Poly<Self>,
            limits: &Limits,
        ) -> Result<[Poly<Self>; 3]> {
            let [g, s, t] = ring.extended_gcd(a, b, limits)?;
            Ok([s, t, g])
        }
    };
}

macro_rules! finite_fields {
    ($($field:ty),*) => {$(
        impl Divisors for $field {
            by_coefficients!();
            by_euclid!();
        }
    )*};
}
finite_fields!(
    PrimeField,
    LongPrimeField,
    SmallField,
    ExtensionField<PrimeField>,
    ExtensionField<LongPrimeField>
);

impl Divisors for Integers {
    by_coefficients!();
    fn primitive(ring: &PolyRing<Self>, f: &Poly<Self>) -> Result<(Integer, Poly<Self>)> {
        let (content, rest) = ring.primitive_part(f);
        // The content is never negative, as in SymPy.
        let is_negative = content.is_negative();
        Ok(if is_negative { (-content, ring.negate(&rest)) } else { (content, rest) })
    }
}

impl Divisors for Rationals {
    by_coefficients!();
    by_euclid!();
    fn primitive(ring: &PolyRing<Self>, f: &Poly<Self>) -> Result<(Fraction, Poly<Self>)> {
        let (whole, below) = common_denominator(f);
        let whole_ring = PolyRing::new(ZZ, ring.variable());
        let (content, rest) = Integers::primitive(&whole_ring, &whole)?;
        Ok((Fraction::new(content, below)?, rest.into_iter().map(Fraction::from).collect()))
    }
}

/// A polynomial in one variable.
///
/// >>> from sorrel import QQ
/// >>> x = QQ["x"].gen()
/// >>> f = x ** 2 - 1
/// >>> f(3), f.gcd(x ** 2 + 2 * x + 1), divmod(f, x + 2)
/// (8, x + 1, (x - 2, 3))
#[pyclass(name = "Polynomial", module = "sorrel", extends = PyElement, frozen)]
pub struct PyPolynomial;

/// The value of an object of this class.
fn value<'a>(own: &'a Bound<'_, PyPolynomial>) -> &'a Value {
    &own.as_super().get().0
}

/// Runs code for the ring that a polynomial is from.
macro_rules! with_poly {
    ($value:expr, $f:ident => $body:expr) => {
        // Only `wrap` makes objects of this class, and it looks at the value first.
        each_poly!(Value, $value, $f => $body, unreachable!("a polynomial that isn't one"))
    };
}

/// Both polynomials in one ring, which has only one variable.
fn both<'py>(own: &Bound<'py, PyPolynomial>, other: &Bound<'py, PyAny>) -> PyResult<[Value; 2]> {
    let both = move_together(value(own), &read_value(other)?)?;
    if each_poly!(Value, &both[0], _f => true, false) {
        return Ok(both);
    }
    let ring = each!(AnyRing, &ring_of(&both[0]), ring => ring.code());
    Err(Failure(Error::unsupported(format!("this method for polynomials in {ring}"))).into())
}

/// This polynomial in the ring that it meets the other one in, if the other one has several variables.
fn in_several<'py>(
    own: &Bound<'py, PyPolynomial>,
    other: &Bound<'py, PyAny>,
) -> PyResult<Option<Bound<'py, PyMPolynomial>>> {
    if !other.is_instance_of::<PyMPolynomial>() {
        return Ok(None);
    }
    let [own, _] = move_together(value(own), &read_value(other)?)?;
    Ok(Some(wrap(other.py(), own)?.cast_into()?))
}

/// The coefficients of a polynomial that is known to be from this ring.
fn same<'a, R: Listed>(_: &Element<R>, other: &'a Value) -> &'a R::Element {
    // Both were moved to one ring before.
    &R::find(other).unwrap_or_else(|| unreachable!("a polynomial from another ring")).value
}

pub fn constant<R: Listed>(ring: &R, value: R::Element) -> Value {
    Listed::keep(Element { ring: Arc::new(ring.clone()), value })
}

#[pymethods]
impl PyPolynomial {
    /// The highest exponent, or -1 for the polynomial 0.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ["x"]([5, 0, 1]).degree()
    /// 2
    fn degree(own: &Bound<'_, Self>) -> isize {
        with_poly!(value(own), f => f.value.len() as isize - 1)
    }

    /// The coefficients as a list, the lowest first. The ring turns such a list into the polynomial.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ["x"]([5, 0, 1]).coefficients()
    /// [5, 0, 1]
    fn coefficients<'py>(own: &Bound<'py, Self>) -> PyResult<Bound<'py, PyList>> {
        with_poly!(value(own), f => {
            let ring = Arc::new(f.ring.base().clone());
            let wrapped = f.value.iter().map(|c| {
                wrap(own.py(), Listed::keep(Element { ring: Arc::clone(&ring), value: c.clone() }))
            });
            PyList::new(own.py(), wrapped.collect::<PyResult<Vec<_>>>()?)
        })
    }

    /// The coefficients as Python's `int`, the lowest first. A number modulo n gives the one from 0 up
    /// to n.
    ///
    /// >>> from sorrel import GF
    /// >>> GF(7)["x"]([5, 0, -1]).to_ints()
    /// [5, 0, 6]
    fn to_ints<'py>(own: &Bound<'py, Self>) -> PyResult<Bound<'py, PyList>> {
        let py = own.py();
        if let Value::IntegerPolys(f) = value(own) {
            let numbers = f.value.iter().map(|c| write_integer(py, c));
            return PyList::new(py, numbers.collect::<PyResult<Vec<_>>>()?);
        }
        with_poly!(value(own), f => {
            let numbers = f.ring.numbers(&f.value).map_err(Failure)?;
            let numbers = numbers.iter().map(|c| write_integer(py, &ZZ.accept(c).map_err(Failure)?));
            PyList::new(py, numbers.collect::<PyResult<Vec<_>>>()?)
        })
    }

    /// The leading coefficient, or 0 for the polynomial 0.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ["x"]([5, 0, 3]).LC()
    /// 3
    #[pyo3(name = "LC")]
    fn leading_coefficient<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        with_poly!(value(own), f => {
            let base = f.ring.base();
            wrap(own.py(), constant(base, f.value.last().cloned().unwrap_or_else(|| base.zero())))
        })
    }

    /// The derivative.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ["x"]([5, 1, 3]).diff()
    /// 6*x + 1
    fn diff<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        wrap(own.py(), with_poly!(value(own), f => f.with(f.ring.derivative(&f.value))))
    }

    /// The greatest common divisor. Over a field its leading coefficient is 1, over ZZ it is positive.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x = ZZ["x"].gen()
    /// >>> (4 * x**2 - 4).gcd(2 * x**2 + 4 * x + 2)
    /// 2*x + 2
    #[pyo3(signature = (other, **limits))]
    fn gcd<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        if let Some(own) = in_several(own, other)? {
            return PyMPolynomial::gcd(&own, other, limits);
        }
        let (py, [a, b], limits) = (own.py(), both(own, other)?, read_limits(limits)?);
        wrap(
            py,
            with_poly!(&a, a => {
                let b = same(a, &b);
                a.with(run(py, limits, |limits| Divisors::gcd(&*a.ring, &a.value, b, limits))?)
            }),
        )
    }

    /// The least common multiple.
    ///
    /// >>> from sorrel import QQ
    /// >>> x = QQ["x"].gen()
    /// >>> (x**2 - 1).lcm(x**2 + 2*x + 1)
    /// x**3 + x**2 - x - 1
    #[pyo3(signature = (other, **limits))]
    fn lcm<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        if let Some(own) = in_several(own, other)? {
            return PyMPolynomial::lcm(&own, other, limits);
        }
        let (py, [a, b], limits) = (own.py(), both(own, other)?, read_limits(limits)?);
        wrap(
            py,
            with_poly!(&a, a => {
                let b = same(a, &b);
                a.with(run(py, limits, |limits| least_multiple(&a.ring, &a.value, b, limits))?)
            }),
        )
    }

    /// Polynomials s, t and g with s*a + t*b = g, the greatest common divisor.
    ///
    /// >>> from sorrel import QQ
    /// >>> x = QQ["x"].gen()
    /// >>> (x**2 + 1).gcdex(x)
    /// (1, -x, 1)
    #[pyo3(signature = (other, **limits))]
    fn gcdex<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyTuple>> {
        let (py, [a, b], limits) = (own.py(), both(own, other)?, read_limits(limits)?);
        let ring = with_quotients(&ring_of(&a)).map_err(Failure)?;
        let [a, b] = [convert(&a, &ring).map_err(Failure)?, convert(&b, &ring).map_err(Failure)?];
        let parts = with_poly!(&a, a => {
            let b = same(a, &b);
            run(py, limits, |limits| Divisors::gcdex(&*a.ring, &a.value, b, limits))?.map(|f| a.with(f))
        });
        PyTuple::new(
            py,
            parts.map(|part| wrap(py, part)).into_iter().collect::<PyResult<Vec<_>>>()?,
        )
    }

    /// The resultant, which is 0 exactly when both polynomials have a common factor.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x = ZZ["x"].gen()
    /// >>> (x**2 - 1).resultant(x - 3)
    /// 8
    #[pyo3(signature = (other, **limits))]
    fn resultant<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        if let Some(among) = in_several(own, other)? {
            // It is about the variable of this polynomial.
            let x = with_poly!(value(own), f => PyString::new(own.py(), f.ring.variable()));
            return PyMPolynomial::resultant(&among, other, Some(&x), limits);
        }
        let (py, [a, b], limits) = (own.py(), both(own, other)?, read_limits(limits)?);
        wrap(
            py,
            with_poly!(&a, a => {
                let b = same(a, &b);
                let value = run(py, limits, |limits| Divisors::resultant(&*a.ring, &a.value, b, limits))?;
                constant(a.ring.base(), value)
            }),
        )
    }

    /// The discriminant, which is 0 exactly when a root is a multiple one.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ["x"]([-1, -1, 1]).discriminant()
    /// 5
    #[pyo3(signature = (**limits))]
    fn discriminant<'py>(
        own: &Bound<'py, Self>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        wrap(
            py,
            with_poly!(value(own), f => {
                let value = run(py, limits, |limits| Divisors::discriminant(&*f.ring, &f.value, limits))?;
                constant(f.ring.base(), value)
            }),
        )
    }

    /// Whether this can't be written as a product of polynomials of lower degree. Constants can't be
    /// written as such a product, but they don't count. Over ZZ, a common factor of the coefficients
    /// doesn't count either.
    ///
    /// >>> from sorrel import GF, ZZ
    /// >>> x = GF(7)["x"].gen()
    /// >>> (x**2 + 1).is_irreducible(), (x**2 - 1).is_irreducible(), ZZ["x"]([2, 2]).is_irreducible()
    /// (True, False, True)
    #[pyo3(signature = (**limits))]
    fn is_irreducible(own: &Bound<'_, Self>, limits: Option<&Bound<'_, PyDict>>) -> PyResult<bool> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_poly!(value(own), f => {
            run(py, limits, |limits| Factors::is_irreducible(&*f.ring, &f.value, limits))
        })
    }

    /// The factors that have no factors of their own, with their exponents, and the unit that is left.
    ///
    /// Over a finite field the highest coefficient of each factor is 1. Over ZZ and QQ each factor has
    /// integer coefficients without a common divisor and a highest one above 0, as in SymPy.
    ///
    /// >>> from sorrel import QQ
    /// >>> print((QQ["x"].gen()**4 + 4).factor())
    /// (x**2 - 2*x + 2) * (x**2 + 2*x + 2)
    #[pyo3(signature = (**limits))]
    fn factor(
        own: &Bound<'_, Self>,
        limits: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<PyFactorization> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_poly!(value(own), f => factor::factorization(py, f, limits))
    }

    /// The same factors as a tuple `(unit, [(factor, exponent), ...])`, as SymPy gives them.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ["x"]([6, 0, -6]).factor_list()
    /// (-6, [(x - 1, 1), (x + 1, 1)])
    #[pyo3(signature = (**limits))]
    fn factor_list<'py>(
        own: &Bound<'py, Self>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyTuple>> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_poly!(value(own), f => factor::listed(py, f, limits, false))
    }

    /// The square-free factorisation `(unit, [(part, exponent), ...])`: the parts have no square
    /// factors and nothing in common, and come by their exponents. Over a field the highest
    /// coefficient of each part is 1, as in SymPy.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x = ZZ["x"].gen()
    /// >>> (2 * (x - 1)**2 * (x + 1)**3).sqf_list()
    /// (2, [(x - 1, 2), (x + 1, 3)])
    #[pyo3(signature = (**limits))]
    fn sqf_list<'py>(
        own: &Bound<'py, Self>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyTuple>> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_poly!(value(own), f => factor::listed(py, f, limits, true))
    }

    /// The polynomial without its square factors: the product of the square-free parts.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x = ZZ["x"].gen()
    /// >>> ((x - 1)**2 * (2 * x + 4)).sqf_part()
    /// x**2 + x - 2
    #[pyo3(signature = (**limits))]
    fn sqf_part<'py>(own: &Bound<'py, Self>, limits: Option<&Bound<'py, PyDict>>) -> Answer<'py> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        wrap(py, with_poly!(value(own), f => f.with(factor::square_free_part(py, f, limits)?)))
    }

    /// Whether no factor comes more than once. A common factor of the coefficients over ZZ doesn't
    /// count, and 0 counts as square-free, as in SymPy.
    ///
    /// >>> from sorrel import GF
    /// >>> x = GF(3)["x"].gen()
    /// >>> (x**2 + 1).is_sqf(), (x**3 + 1).is_sqf()
    /// (True, False)
    #[pyo3(signature = (**limits))]
    fn is_sqf(own: &Bound<'_, Self>, limits: Option<&Bound<'_, PyDict>>) -> PyResult<bool> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_poly!(value(own), f => factor::is_square_free(py, f, limits))
    }

    /// The roots in the ring of the coefficients as a dict, with their multiplicities, the smallest
    /// root first. For the rational roots of a polynomial over ZZ, ask the same polynomial over QQ.
    ///
    /// >>> from sorrel import GF, QQ
    /// >>> x = QQ["x"].gen()
    /// >>> ((x - 3)**2 * (2 * x + 1) * (x**2 + 1)).roots(), GF(7)["x"]([6, 0, 0, 1]).roots()
    /// ({QQ(-1, 2): 1, 3: 2}, {GF(7)(1): 1, GF(7)(2): 1, GF(7)(4): 1})
    #[pyo3(signature = (**limits))]
    fn roots<'py>(
        own: &Bound<'py, Self>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_poly!(value(own), f => factor::roots(py, f, limits))
    }

    /// Whether this is one of the cyclotomic polynomials, whose roots are all the complex numbers of
    /// one order.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x = ZZ["x"].gen()
    /// >>> (x**4 + 1).is_cyclotomic(), (x**4 + 2).is_cyclotomic()
    /// (True, False)
    #[pyo3(signature = (**limits))]
    fn is_cyclotomic(own: &Bound<'_, Self>, limits: Option<&Bound<'_, PyDict>>) -> PyResult<bool> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_poly!(value(own), f => {
            run(py, limits, |limits| Factors::is_cyclotomic(&*f.ring, &f.value, limits))
        })
    }

    /// Polynomials f1, f2, ... with f = f1(f2(...)), as many as there can be.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x = ZZ["x"].gen()
    /// >>> (x**4 + 2 * x**3 - x - 1).decompose()
    /// [x**2 - x - 1, x**2 + x]
    #[pyo3(signature = (**limits))]
    fn decompose<'py>(
        own: &Bound<'py, Self>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyList>> {
        one_variable::decompose(own.py(), value(own), read_limits(limits)?)
    }

    /// Sturm's chain. At two numbers, its values change their signs by as much more often at the first
    /// one as there are real roots in between.
    ///
    /// >>> from sorrel import QQ
    /// >>> (QQ["x"].gen()**3 - 2).sturm()
    /// [x**3 - 2, 3*x**2, 2]
    #[pyo3(signature = (**limits))]
    fn sturm<'py>(
        own: &Bound<'py, Self>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyList>> {
        one_variable::sturm(own.py(), value(own), read_limits(limits)?)
    }

    /// The factors g with their k, such that the polynomial is the product of all g(x) * g(x - 1) * ... with
    /// k numbers each, and a number.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x = ZZ["x"].gen()
    /// >>> (x**5 + 2 * x**4 - x**3 - 2 * x**2).gff_list()
    /// [(x, 1), (x + 2, 4)]
    #[pyo3(signature = (**limits))]
    fn gff_list<'py>(
        own: &Bound<'py, Self>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyList>> {
        one_variable::gff_list(own.py(), value(own), read_limits(limits)?)
    }

    /// q**n * f(p / q), where n is the degree of f.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x = ZZ["x"].gen()
    /// >>> (x**2 - 2 * x + 1).transform(x + 1, x - 1)
    /// 4
    #[pyo3(signature = (p, q, **limits))]
    fn transform<'py>(
        own: &Bound<'py, Self>,
        p: &Bound<'py, PyAny>,
        q: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        let [p, q] = move_together(&read_value(p)?, &read_value(q)?)?;
        let ring = common(&ring_of(value(own)), &ring_of(&p)).map_err(Failure)?;
        with_poly!(&convert(value(own), &ring).map_err(Failure)?, f => {
            let [p, q] = [f.ring.take(&p).map_err(Failure)?, f.ring.take(&q).map_err(Failure)?];
            wrap(py, f.with(run(py, limits, |limits| f.ring.transform(&f.value, &p, &q, limits))?))
        })
    }

    /// The polynomial g of a degree below n for which f * g - 1 is a multiple of x**n.
    ///
    /// >>> from sorrel import ZZ
    /// >>> (1 - ZZ["x"].gen()).revert(4)
    /// x**3 + x**2 + x + 1
    #[pyo3(signature = (n, **limits))]
    fn revert<'py>(
        own: &Bound<'py, Self>,
        n: usize,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_poly!(value(own), f => {
            wrap(py, f.with(run(py, limits, |limits| f.ring.inverse_series(&f.value, n, limits))?))
        })
    }

    /// Where the real roots are: for each one an interval that no other root is in, and how often the root
    /// comes. If a root is known exactly, both ends are the same.
    ///
    /// With `eps`, every interval is shorter than that. Roots below `inf` and above `sup` are left out.
    ///
    /// >>> from sorrel import QQ
    /// >>> x = QQ["x"].gen()
    /// >>> ((x**2 - 3) * (x + 1)**2).intervals()
    /// [((-2, -1), 1), ((-1, -1), 2), ((1, 2), 1)]
    /// >>> (x**2 - 3).intervals(eps=QQ(1, 100), inf=0)
    /// [((QQ(19, 11), QQ(26, 15)), 1)]
    #[pyo3(signature = (eps=None, inf=None, sup=None, **limits))]
    fn intervals<'py>(
        own: &Bound<'py, Self>,
        eps: Option<&Bound<'py, PyAny>>,
        inf: Option<&Bound<'py, PyAny>>,
        sup: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyList>> {
        one_variable::intervals(own.py(), value(own), [eps, inf, sup], read_limits(limits)?)
    }

    /// A shorter interval around the only root between s and t. It is shorter than `eps`, or the result of
    /// so many `steps`.
    ///
    /// >>> from sorrel import QQ
    /// >>> (QQ["x"].gen()**2 - 3).refine_root(1, 2, eps=QQ(1, 100))
    /// (QQ(19, 11), QQ(26, 15))
    #[pyo3(signature = (s, t, eps=None, steps=None, **limits))]
    fn refine_root<'py>(
        own: &Bound<'py, Self>,
        s: &Bound<'py, PyAny>,
        t: &Bound<'py, PyAny>,
        eps: Option<&Bound<'py, PyAny>>,
        steps: Option<usize>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyTuple>> {
        one_variable::refined(own.py(), value(own), [s, t], eps, steps, read_limits(limits)?)
    }

    /// How many different real roots there are from `inf` to `sup`, with both of them.
    ///
    /// >>> from sorrel import QQ
    /// >>> f = QQ["x"].gen()**4 - 4
    /// >>> f.count_roots(), f.count_roots(inf=0)
    /// (2, 1)
    #[pyo3(signature = (inf=None, sup=None, **limits))]
    fn count_roots(
        own: &Bound<'_, Self>,
        inf: Option<&Bound<'_, PyAny>>,
        sup: Option<&Bound<'_, PyAny>>,
        limits: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<usize> {
        one_variable::count_roots(own.py(), value(own), inf, sup, read_limits(limits)?)
    }

    /// The polynomial divided by its leading coefficient.
    ///
    /// >>> from sorrel import ZZ
    /// >>> ZZ["x"]([1, 2]).monic()
    /// x + QQ(1, 2)
    fn monic<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        let ring = with_quotients(&ring_of(value(own))).map_err(Failure)?;
        let moved = convert(value(own), &ring).map_err(Failure)?;
        wrap(
            own.py(),
            with_poly!(&moved, f => {
                let base = f.ring.base();
                let unit = f.value.last().map_or_else(|| Ok(base.one()), |top| base.inverse(top));
                f.with(f.ring.scaled(&f.value, &unit.map_err(Failure)?))
            }),
        )
    }

    /// The content and the primitive part: the largest number that divides all coefficients, and the
    /// polynomial divided by it.
    ///
    /// >>> from sorrel import QQ, ZZ
    /// >>> ZZ["x"]([-6, 4]).primitive(), QQ["x"]([QQ(4, 9), QQ(2, 3)]).primitive()
    /// ((2, 2*x - 3), (QQ(2, 9), 3*x + 2))
    fn primitive<'py>(own: &Bound<'py, Self>) -> PyResult<(Bound<'py, PyAny>, Bound<'py, PyAny>)> {
        let py = own.py();
        with_poly!(value(own), f => {
            let (content, rest) = Divisors::primitive(&*f.ring, &f.value).map_err(Failure)?;
            Ok((wrap(py, constant(f.ring.base(), content))?, wrap(py, f.with(rest))?))
        })
    }

    /// The values at all points of a list. For many points this is faster than one after the other.
    ///
    /// >>> from sorrel import GF
    /// >>> x = GF(7)["x"].gen()
    /// >>> (x**2 + 1).values([0, 1, 2])
    /// [GF(7)(1), GF(7)(2), GF(7)(5)]
    #[pyo3(signature = (points, **limits))]
    fn values<'py>(
        own: &Bound<'py, Self>,
        points: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyList>> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_poly!(value(own), f => {
            let base = Arc::new(f.ring.base().clone());
            let points = elements(&*base, points)?;
            let values = run(py, limits, |limits| f.ring.values(&f.value, &points, limits))?;
            let wrapped = values.into_iter().map(|value| {
                wrap(py, Listed::keep(Element { ring: Arc::clone(&base), value }))
            });
            PyList::new(py, wrapped.collect::<PyResult<Vec<_>>>()?)
        })
    }

    /// The value at a number. For another polynomial it is the composition of both.
    ///
    /// >>> from sorrel import QQ
    /// >>> x = QQ["x"].gen()
    /// >>> f = x**2 + 1
    /// >>> y = QQ["y"].gen()
    /// >>> f(QQ(1, 2)), f(x + 1), f(y)
    /// (QQ(5, 4), x**2 + 2*x + 2, y**2 + 1)
    #[pyo3(signature = (at, /, **limits))]
    fn __call__<'py>(
        own: &Bound<'py, Self>,
        at: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let py = own.py();
        let variables = |value: &Value| each!(AnyRing, &ring_of(value), ring => ring.parts()).2;
        let others = variables(&read_value(at)?);
        if others != Variables::None && others != variables(value(own)) {
            let ring = with_terms(&ring_of(value(own)))?;
            let own = wrap(py, convert(value(own), &ring).map_err(Failure)?)?;
            return PyMPolynomial::__call__(own.cast()?, &PyTuple::new(py, [at])?, limits);
        }
        let limits = read_limits(limits)?;
        if others != Variables::None {
            let [f, at] = both(own, at)?;
            return wrap(
                py,
                with_poly!(&f, f => {
                    let at = same(f, &at);
                    f.with(run(py, limits, |limits| f.ring.compose(&f.value, at, limits))?)
                }),
            );
        }
        let f = with_value(at, |at| {
            let ring = common(&ring_of(value(own)), &ring_of(at)).map_err(Failure)?;
            Ok(convert(value(own), &ring).map_err(Failure)?)
        })?;
        let f = f.ok_or_else(|| PyTypeError::new_err(format!("{at} is not a number")))?;
        wrap(
            py,
            with_poly!(&f, f => {
                let at = element(f.ring.base(), at)?;
                let value = run(py, limits, |limits| f.ring.values(&f.value, &[at], limits))?;
                constant(f.ring.base(), value.into_iter().next().unwrap_or_else(|| f.ring.base().zero()))
            }),
        )
    }

    /// The coefficient of x**place, which is 0 above the degree.
    fn __getitem__<'py>(own: &Bound<'py, Self>, place: usize) -> Answer<'py> {
        with_poly!(value(own), f => {
            let base = f.ring.base();
            wrap(own.py(), constant(base, f.value.get(place).cloned().unwrap_or_else(|| base.zero())))
        })
    }
    fn __iter__<'py>(own: &Bound<'py, Self>) -> PyResult<Bound<'py, PyIterator>> {
        PyPolynomial::coefficients(own)?.try_iter()
    }
    /// How many coefficients there are, which is one more than the degree.
    fn __len__(own: &Bound<'_, Self>) -> usize {
        with_poly!(value(own), f => f.value.len())
    }
}

/// `a * b / gcd(a, b)`.
fn least_multiple<R: Divisors>(
    ring: &PolyRing<R>,
    a: &Poly<R>,
    b: &Poly<R>,
    limits: &Limits,
) -> Result<Poly<R>> {
    let divisor = R::gcd(ring, a, b, limits)?;
    if divisor.is_empty() {
        return Ok(divisor);
    }
    let multiple = ring.multiply(&ring.divide_exactly(a, &divisor, limits)?, b, limits)?;
    // The same form as the greatest common divisor has.
    R::gcd(ring, &multiple, &ring.zero(), limits)
}
