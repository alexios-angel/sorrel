//! What polynomials in several variables can do besides the operators.

use crate::convert::{Convert, Numbers, Plain, common, convert, with_quotients};
use crate::element::{Answer, PyElement, read_value, whole_argument, wrap};
use crate::errors::Failure;
use crate::factor::PyFactorization;
use crate::numbers::write_integer;
use crate::operators::{integer, move_together, ring_of};
use crate::ring::{PyRing, element};
use crate::rings::{AnyRing, Element, Listed, Value, Variables, each, each_poly, each_several};
use crate::work::{read_limits, run};
use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyIterator, PyList, PySet, PyString, PyTuple};
use sorrel_base::{Error, Limits, Result};
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_int::{Fraction, Integer};
use sorrel_mpoly::{Factorization, MPoly, MPolyRing, Multivariate};
use sorrel_ring::{
    Integers, LongPrimeField, LongResiduesModN, PrimeField, Rationals, ResiduesModN, Ring, ZZ,
};
use std::sync::Arc;

/// Two polynomials.
type Two<E> = [MPoly<E>; 2];

/// What only some rings can do with polynomials in several variables. The versions here refuse by name.
pub trait Factors: Numbers + Multivariate {
    fn gcd(
        ring: &MPolyRing<Self>,
        _: &Two<Self::Element>,
        _: &Limits,
    ) -> Result<MPoly<Self::Element>> {
        Err(refusal(ring, "common divisors"))
    }
    /// The greatest common divisor, and both polynomials divided by it.
    fn cofactors(
        ring: &MPolyRing<Self>,
        _: &Two<Self::Element>,
        _: &Limits,
    ) -> Result<[MPoly<Self::Element>; 3]> {
        Err(refusal(ring, "common divisors"))
    }
    fn lcm(
        ring: &MPolyRing<Self>,
        _: &Two<Self::Element>,
        _: &Limits,
    ) -> Result<MPoly<Self::Element>> {
        Err(refusal(ring, "common multiples"))
    }
    /// The content with respect to a variable, and the polynomial divided by it.
    fn primitive_in(
        ring: &MPolyRing<Self>,
        _: &MPoly<Self::Element>,
        _: usize,
        _: &Limits,
    ) -> Result<Two<Self::Element>> {
        Err(refusal(ring, "the content of a polynomial"))
    }
    /// The same for the common divisor of all numbers in the polynomial.
    fn primitive(
        ring: &MPolyRing<Self>,
        _: &MPoly<Self::Element>,
    ) -> Result<(Self::Element, MPoly<Self::Element>)> {
        Err(refusal(ring, "the content of a polynomial"))
    }
    fn resultant(
        ring: &MPolyRing<Self>,
        _: &Two<Self::Element>,
        _: usize,
        _: &Limits,
    ) -> Result<MPoly<Self::Element>> {
        Err(refusal(ring, "resultants"))
    }
    fn subresultants(
        ring: &MPolyRing<Self>,
        _: &Two<Self::Element>,
        _: usize,
        _: &Limits,
    ) -> Result<Vec<MPoly<Self::Element>>> {
        Err(refusal(ring, "subresultants"))
    }
    fn discriminant(
        ring: &MPolyRing<Self>,
        _: &MPoly<Self::Element>,
        _: usize,
        _: &Limits,
    ) -> Result<MPoly<Self::Element>> {
        Err(refusal(ring, "discriminants"))
    }
    /// The factors that have no factors of their own, with their exponents and the number that is left.
    fn factor_list(
        ring: &MPolyRing<Self>,
        _: &MPoly<Self::Element>,
        _: &Limits,
    ) -> Result<Factorization<Self::Element>> {
        Err(refusal(ring, "factoring"))
    }
    /// The square-free parts, one for each exponent, and the number that is left.
    fn sqf_list(
        ring: &MPolyRing<Self>,
        _: &MPoly<Self::Element>,
        _: &Limits,
    ) -> Result<Factorization<Self::Element>> {
        Err(refusal(ring, "square-free factoring"))
    }
}

fn refusal<R: Numbers + Multivariate>(ring: &MPolyRing<R>, what: &str) -> Error {
    let variables = Variables::Several(ring.variables().to_vec(), ring.order());
    Error::unsupported(format!("{what} in {}", variables.code(&ring.base().name())))
}

impl Factors for ResiduesModN {}
impl Factors for LongResiduesModN {}

macro_rules! over_domains {
    ($($ring:ty: $($primitive:ident)?;)*) => {$(
        impl Factors for $ring {
            fn gcd(
                ring: &MPolyRing<Self>,
                [a, b]: &Two<Self::Element>,
                limits: &Limits,
            ) -> Result<MPoly<Self::Element>> {
                ring.gcd(a, b, limits)
            }
            fn cofactors(
                ring: &MPolyRing<Self>,
                [a, b]: &Two<Self::Element>,
                limits: &Limits,
            ) -> Result<[MPoly<Self::Element>; 3]> {
                ring.cofactors(a, b, limits)
            }
            fn lcm(
                ring: &MPolyRing<Self>,
                [a, b]: &Two<Self::Element>,
                limits: &Limits,
            ) -> Result<MPoly<Self::Element>> {
                ring.lcm(a, b, limits)
            }
            fn primitive_in(
                ring: &MPolyRing<Self>,
                f: &MPoly<Self::Element>,
                i: usize,
                limits: &Limits,
            ) -> Result<Two<Self::Element>> {
                ring.primitive_part_in(f, i, limits).map(Into::into)
            }
            $(
                fn primitive(
                    ring: &MPolyRing<Self>,
                    f: &MPoly<Self::Element>,
                ) -> Result<(Self::Element, MPoly<Self::Element>)> {
                    Ok(ring.$primitive(f))
                }
                fn factor_list(
                    ring: &MPolyRing<Self>,
                    f: &MPoly<Self::Element>,
                    limits: &Limits,
                ) -> Result<Factorization<Self::Element>> {
                    ring.factor(f, limits)
                }
                fn sqf_list(
                    ring: &MPolyRing<Self>,
                    f: &MPoly<Self::Element>,
                    limits: &Limits,
                ) -> Result<Factorization<Self::Element>> {
                    ring.square_free(f, limits)
                }
            )?
            fn resultant(
                ring: &MPolyRing<Self>,
                [a, b]: &Two<Self::Element>,
                i: usize,
                limits: &Limits,
            ) -> Result<MPoly<Self::Element>> {
                ring.resultant(a, b, i, limits)
            }
            fn subresultants(
                ring: &MPolyRing<Self>,
                [a, b]: &Two<Self::Element>,
                i: usize,
                limits: &Limits,
            ) -> Result<Vec<MPoly<Self::Element>>> {
                ring.subresultants(a, b, i, limits)
            }
            fn discriminant(
                ring: &MPolyRing<Self>,
                f: &MPoly<Self::Element>,
                i: usize,
                limits: &Limits,
            ) -> Result<MPoly<Self::Element>> {
                ring.discriminant(f, i, limits)
            }
        }
    )*};
}
over_domains! {
    Integers: primitive_part;
    Rationals: primitive_part;
    PrimeField:;
    LongPrimeField:;
    SmallField:;
    ExtensionField<PrimeField>:;
    ExtensionField<LongPrimeField>:;
}

/// A polynomial in several variables.
///
/// The variables in the arguments of its methods are given as themselves, by their names, or by their
/// numbers. Without one, the first variable is meant.
///
/// >>> from sorrel import QQ
/// >>> x, y = QQ["x", "y"].gens()
/// >>> f = x**2 - y**2
/// >>> f(3, 2), f.gcd((x + y)**2), f.degree(y), f / (x - y)
/// (5, x + y, 2, x + y)
#[pyclass(name = "MPolynomial", module = "sorrel", extends = PyElement, frozen)]
pub struct PyMPolynomial;

/// The value of an object of this class.
fn value<'a>(own: &'a Bound<'_, PyMPolynomial>) -> &'a Value {
    &own.as_super().get().0
}

/// Runs code for the ring that a polynomial is from.
macro_rules! with_several {
    ($value:expr, $f:ident => $body:expr) => {
        // Only `wrap` makes objects of this class, and it looks at the value first. A ring that this one
        // gets to by itself has several variables, too.
        each_several!(Value, $value, $f => $body, unreachable!("a polynomial that isn't one"))
    };
}

/// Both polynomials in one ring.
fn both<'py>(own: &Bound<'py, PyMPolynomial>, other: &Bound<'py, PyAny>) -> PyResult<[Value; 2]> {
    move_together(value(own), &read_value(other)?)
}

/// The coefficients of a polynomial that is known to be from this ring.
fn same<'a, R: Listed>(_: &Element<R>, other: &'a Value) -> &'a R::Element {
    &R::find(other).unwrap_or_else(|| unreachable!("a polynomial from another ring")).value
}

/// A number from the ring of the coefficients, ready for Python.
fn number<'py, R: Listed>(py: Python<'py>, ring: &R, number: &R::Element) -> Answer<'py> {
    wrap(py, Listed::keep(Element { ring: Arc::new(ring.clone()), value: number.clone() }))
}

/// The number of a variable that is given as itself, by its name, or by its number. Without one, it is
/// the first.
fn place<R: Convert>(
    ring: &R,
    names: &[String],
    variable: Option<&Bound<'_, PyAny>>,
) -> PyResult<usize> {
    let Some(variable) = variable else { return Ok(0) };
    let name = match variable.cast::<PyElement>() {
        // The text of a polynomial is only a name if it is this variable.
        Ok(f) => {
            let text = |f: &Value| {
                each_poly!(Value, f, f => Some(f.ring.text(&f.value)), {
                    each_several!(Value, f, f => Some(f.ring.text(&f.value)), None)
                })
            };
            text(&f.get().0)
        }
        Err(_) => variable.cast::<PyString>().ok().map(|name| name.to_string()),
    };
    let place = match name {
        Some(name) => names.iter().position(|other| *other == name),
        None => whole_argument(variable)?.to_u64().and_then(|i| usize::try_from(i).ok()),
    };
    let no_variable = || Error::invalid(format!("{variable} is not a variable of {}", ring.code()));
    Ok(place.filter(|&place| place < names.len()).ok_or_else(no_variable).map_err(Failure)?)
}

/// The exponents of a monomial.
fn exponents(list: &Bound<'_, PyAny>) -> PyResult<Vec<u64>> {
    let exponent = |e: Bound<'_, PyAny>| {
        let e = whole_argument(&e)?;
        let why = || match e.is_negative() {
            true => Error::invalid(format!("the exponent {e} is below 0")),
            false => Error::unsupported("exponents from 2^63 on"),
        };
        Ok(e.to_u64().ok_or_else(why).map_err(Failure)?)
    };
    let list = list.try_iter().map_err(|_| {
        PyTypeError::new_err("a monomial is given by all its exponents, as in (2, 0)")
    })?;
    list.map(|e| exponent(e?)).collect()
}

/// Terms from a dict, or from a list of pairs. Each has the exponents of all variables, and a coefficient. If
/// there is only one variable, its exponent may be a number.
pub fn read_terms<R: Convert>(
    base: &R,
    count: usize,
    terms: &Bound<'_, PyAny>,
) -> PyResult<Vec<(Vec<u64>, R::Element)>> {
    let pairs = match terms.cast::<PyDict>() {
        Ok(terms) => terms.items().into_any(),
        Err(_) => terms.clone(),
    };
    let read = |pair: Bound<'_, PyAny>| {
        let (monomial, c): (Bound<'_, PyAny>, Bound<'_, PyAny>) = pair.extract()?;
        let is_number = count == 1 && monomial.hasattr("__index__")?;
        let monomial =
            if is_number { PyTuple::new(c.py(), [monomial])?.into_any() } else { monomial };
        let exponents = exponents(&monomial)?;
        if exponents.len() != count {
            let why = format!("{monomial} doesn't have the exponents of {count} variables");
            return Err(Failure(Error::invalid(why)).into());
        }
        Ok((exponents, element(base, &c)?))
    };
    pairs.try_iter()?.map(|pair| read(pair?)).collect()
}

/// The polynomial with these terms.
pub fn from_terms<R: Convert + Multivariate>(
    ring: &MPolyRing<R>,
    terms: &Bound<'_, PyAny>,
) -> PyResult<MPoly<R::Element>> {
    let terms = read_terms(ring.base(), ring.variables().len(), terms)?;
    Ok(ring.from_terms(terms).map_err(Failure)?)
}

/// What stands in the places of some variables.
type Places = Vec<(usize, Value)>;

/// Reads `x, a`, or a dict or a list of such pairs.
fn read_places(f: &Value, x: &Bound<'_, PyAny>, a: Option<&Bound<'_, PyAny>>) -> PyResult<Places> {
    let pairs: Vec<(Bound<'_, PyAny>, Bound<'_, PyAny>)> = match (a, x.cast::<PyDict>()) {
        (Some(a), _) => vec![(x.clone(), a.clone())],
        (None, Ok(pairs)) => pairs.iter().collect(),
        (None, Err(_)) => x.extract()?,
    };
    with_several!(f, f => {
        let place = |x| place(&*f.ring, f.ring.variables(), Some(x));
        pairs.iter().map(|(x, a)| Ok((place(x)?, read_value(a)?))).collect()
    })
}

fn is_number(value: &Value) -> bool {
    each!(AnyRing, &ring_of(value), ring => ring.parts()).2 == Variables::None
}

/// The polynomial with numbers in the places of some variables, still with all variables.
fn with_numbers(f: &Value, places: &Places, py: Python<'_>, limits: &Limits) -> PyResult<Value> {
    let mut ring = ring_of(f);
    for (_, value) in places {
        ring = common(&ring, &ring_of(value)).map_err(Failure)?;
    }
    with_several!(&convert(f, &ring).map_err(Failure)?, f => {
        let number = |(i, value): &(usize, Value)| Ok((*i, f.ring.base().take(value)?));
        let numbers = places.iter().map(number).collect::<Result<Vec<_>>>().map_err(Failure)?;
        Ok(f.with(run(py, limits.clone(), |limits| f.ring.evaluate(&f.value, &numbers, limits))?))
    })
}

/// The ring without some variables. With a single one left, it is the ring of polynomials in this one.
fn without(ring: &AnyRing, places: &Places) -> PyResult<AnyRing> {
    let (base, _, variables) = each!(AnyRing, ring, ring => ring.parts());
    let Variables::Several(names, order) = variables else { return Ok(base) };
    let is_left = |i: &usize| places.iter().all(|(place, _)| place != i);
    let mut left: Vec<String> =
        (0..names.len()).filter(is_left).map(|i| names[i].clone()).collect();
    let variables = match left.len() {
        0 => Variables::None,
        1 => Variables::One(left.swap_remove(0)),
        _ => Variables::Several(left, order),
    };
    Ok(each!(AnyRing, &base, base => base.polynomials(&variables)).map_err(Failure)?)
}

/// The polynomial with other polynomials in the places of all variables. They are from the ring `into`,
/// which has several variables.
fn composed(
    f: &Value,
    into: &AnyRing,
    values: &[Value],
    py: Python<'_>,
    limits: Limits,
) -> PyResult<Value> {
    let (base, ..) = each!(AnyRing, into, ring => ring.parts());
    let (_, _, own) = each!(AnyRing, &ring_of(f), ring => ring.parts());
    let ring = each!(AnyRing, &base, base => base.polynomials(&own)).map_err(Failure)?;
    let zero = convert(&integer(Integer::ZERO), into).map_err(Failure)?;
    let values = values.iter().map(|value| convert(value, into)).collect::<Result<Vec<_>>>();
    let values = values.map_err(Failure)?;
    with_several!(&convert(f, &ring).map_err(Failure)?, f => {
        let values: Vec<_> = values.iter().map(|value| same(f, value).clone()).collect();
        let into = Listed::find(&zero).map(|zero: &Element<_>| Arc::clone(&zero.ring));
        let into = into.unwrap_or_else(|| Arc::clone(&f.ring));
        let value = run(py, limits, |limits| f.ring.compose(&f.value, &into, &values, limits))?;
        Ok(Listed::keep(Element { ring: into, value }))
    })
}

/// A list of polynomials as Python objects.
fn wrap_all<'py, R: Listed>(
    py: Python<'py>,
    f: &Element<R>,
    list: impl IntoIterator<Item = R::Element>,
) -> PyResult<Bound<'py, PyList>> {
    PyList::new(py, list.into_iter().map(|g| wrap(py, f.with(g))).collect::<PyResult<Vec<_>>>()?)
}

/// A factorisation as SymPy gives it: the number that is left, and the factors with their exponents.
type Pairs<'py> = (Bound<'py, PyAny>, Vec<(Bound<'py, PyAny>, usize)>);

/// A factorisation, ready for Python.
fn pairs<'py, R: Listed + Multivariate>(
    py: Python<'py>,
    f: &Element<MPolyRing<R>>,
    found: Factorization<R::Element>,
) -> PyResult<Pairs<'py>>
where
    MPolyRing<R>: Listed<Element = MPoly<R::Element>>,
{
    let unit = number(py, f.ring.base(), &found.unit)?;
    let factors = found.factors.into_iter().map(|(g, e)| Ok((wrap(py, f.with(g))?, e)));
    Ok((unit, factors.collect::<PyResult<_>>()?))
}

/// What `f.factor()` gives: the same class as for polynomials in one variable.
fn factorization<R: Listed + Multivariate>(
    py: Python<'_>,
    f: &Element<MPolyRing<R>>,
    found: Factorization<R::Element>,
) -> PyResult<PyFactorization>
where
    MPolyRing<R>: Convert + Listed<Element = MPoly<R::Element>>,
{
    let text = product_text(&f.ring, &found);
    let ring = Py::new(py, PyRing(Listed::any(Arc::clone(&f.ring))))?;
    let (unit, pairs) = pairs(py, f, found)?;
    let pairs = PyList::new(py, pairs)?.unbind();
    Ok(PyFactorization::from_parts(ring, unit.unbind(), pairs, text))
}

/// The product as Python code, such as `-2 * y * (x - 1) * (x + 1)`. Only a variable needs no
/// brackets, because the factors over ZZ and QQ are not numbers times something else.
fn product_text<R: Multivariate>(ring: &MPolyRing<R>, found: &Factorization<R::Element>) -> String
where
    MPolyRing<R>: Convert + Listed<Element = MPoly<R::Element>>,
{
    let power = |(g, e): &(MPoly<R::Element>, usize)| {
        let text = ring.show_element(g);
        let text = if ring.variables().contains(&text) { text } else { format!("({text})") };
        if *e == 1 { text } else { format!("{text}**{e}") }
    };
    let product = found.factors.iter().map(power).collect::<Vec<_>>().join(" * ");
    let unit = ring.show_element(&ring.constant(found.unit.clone()));
    match unit.as_str() {
        _ if product.is_empty() => unit,
        "1" => product,
        "-1" => format!("-{product}"),
        _ => format!("{unit} * {product}"),
    }
}

/// Puts in the parts that are 1, for the exponents below the highest one that no part has.
fn with_ones<R: Multivariate>(ring: &MPolyRing<R>, parts: &mut Vec<(MPoly<R::Element>, usize)>) {
    let highest = parts.last().map_or(0, |(_, e)| *e);
    for e in 1..highest {
        if !parts.iter().any(|(_, k)| *k == e) {
            parts.push((ring.one(), e));
        }
    }
    parts.sort_by_key(|(_, e)| *e);
}

/// Degrees as Python's `int`. The polynomial 0 has the degree -1, as in one variable.
fn degree(e: Option<u64>) -> i64 {
    e.map_or(-1, |e| e as i64)
}

#[pymethods]
impl PyMPolynomial {
    /// The highest exponent of a variable, or -1 for the polynomial 0.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> f = x**2 * y + y**3
    /// >>> f.degree(), f.degree(y), f.degree("y")
    /// (2, 3, 3)
    #[pyo3(signature = (x=None))]
    fn degree(own: &Bound<'_, Self>, x: Option<&Bound<'_, PyAny>>) -> PyResult<i64> {
        with_several!(value(own), f => {
            let place = place(&*f.ring, f.ring.variables(), x)?;
            Ok(degree(f.ring.degrees(&f.value).map(|degrees| degrees[place])))
        })
    }

    /// The highest exponents of all variables.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 * y + y**3).degrees()
    /// (2, 3)
    fn degrees<'py>(own: &Bound<'py, Self>) -> PyResult<Bound<'py, PyTuple>> {
        with_several!(value(own), f => {
            let count = f.ring.variables().len();
            let degrees = f.ring.degrees(&f.value);
            PyTuple::new(own.py(), (0..count).map(|i| degree(degrees.as_ref().map(|e| e[i]))))
        })
    }

    /// The largest sum of the exponents in a term, or -1 for the polynomial 0.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 * y**2 + y**3).total_degree()
    /// 4
    fn total_degree(own: &Bound<'_, Self>) -> i64 {
        with_several!(value(own), f => degree(f.ring.total_degree(&f.value)))
    }

    /// The exponents of all terms, those of the highest term first.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 + 3*y).monomials()
    /// [(2, 0), (0, 1)]
    fn monomials<'py>(own: &Bound<'py, Self>) -> PyResult<Bound<'py, PyList>> {
        with_several!(value(own), f => {
            let monomials = f.ring.terms(&f.value).map(|(e, _)| PyTuple::new(own.py(), e));
            PyList::new(own.py(), monomials.collect::<PyResult<Vec<_>>>()?)
        })
    }

    /// The coefficients of all terms, that of the highest term first.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 + 3*y).coefficients()
    /// [1, 3]
    fn coefficients<'py>(own: &Bound<'py, Self>) -> PyResult<Bound<'py, PyList>> {
        with_several!(value(own), f => {
            let base = f.ring.base();
            let numbers = f.value.coefficients().iter().map(|c| number(own.py(), base, c));
            PyList::new(own.py(), numbers.collect::<PyResult<Vec<_>>>()?)
        })
    }

    /// The exponents and the coefficient of each term, the highest term first. The ring turns such a list
    /// into the polynomial.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 + 3*y).terms()
    /// [((2, 0), 1), ((0, 1), 3)]
    fn terms<'py>(own: &Bound<'py, Self>) -> PyResult<Bound<'py, PyList>> {
        let py = own.py();
        with_several!(value(own), f => {
            let term = |(e, c)| Ok((PyTuple::new(py, e)?, number(py, f.ring.base(), c)?));
            PyList::new(py, f.ring.terms(&f.value).map(term).collect::<PyResult<Vec<_>>>()?)
        })
    }

    /// The coefficient of a monomial, which is given by its exponents or as a polynomial. `f[2, 0]` is
    /// short for this.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> f = 5 * x**2 * y + 3
    /// >>> f.coefficient((2, 1)), f.coefficient(x**2 * y), f.coefficient(1), f[1, 1]
    /// (5, 5, 3, 0)
    fn coefficient<'py>(own: &Bound<'py, Self>, monomial: &Bound<'py, PyAny>) -> Answer<'py> {
        with_several!(value(own), f => {
            let exponents = if monomial.hasattr("__index__")? || monomial.is_instance_of::<PyElement>() {
                let monomial = element(&*f.ring, monomial)?;
                let mut terms = f.ring.terms(&monomial);
                match (terms.next(), terms.next()) {
                    (Some((exponents, c)), None) if f.ring.base().is_one(c) => exponents,
                    _ => {
                        let why = format!("{} is not a monomial", f.ring.text(&monomial));
                        return Err(Failure(Error::invalid(why)).into());
                    }
                }
            } else {
                exponents(monomial)?
            };
            let c = f.ring.coefficient(&f.value, &exponents).map_err(Failure)?;
            number(own.py(), f.ring.base(), &c)
        })
    }

    /// The coefficient of a power of one variable, which is a polynomial in the others.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 * y + 3 * x**2 + y).coeff_wrt(x, 2)
    /// y + 3
    fn coeff_wrt<'py>(own: &Bound<'py, Self>, x: &Bound<'py, PyAny>, degree: u64) -> Answer<'py> {
        with_several!(value(own), f => {
            let place = place(&*f.ring, f.ring.variables(), Some(x))?;
            let parts = f.ring.coefficients_in(&f.value, place).map_err(Failure)?;
            let part = parts.into_iter().find(|(e, _)| *e == degree);
            wrap(own.py(), f.with(part.map_or_else(|| f.ring.zero(), |(_, part)| part)))
        })
    }

    /// The coefficient of the highest term, or 0 for the polynomial 0.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (3 * x * y + y**5).LC()
    /// 3
    #[pyo3(name = "LC")]
    fn leading_coefficient<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        with_several!(value(own), f => {
            let base = f.ring.base();
            let c = f.value.coefficients().first().cloned().unwrap_or_else(|| base.zero());
            number(own.py(), base, &c)
        })
    }

    /// The exponents of the highest term.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (3 * x * y + y**5).LM()
    /// (1, 1)
    #[pyo3(name = "LM")]
    fn leading_monomial<'py>(own: &Bound<'py, Self>) -> PyResult<Bound<'py, PyTuple>> {
        with_several!(value(own), f => {
            let highest = f.ring.terms(&f.value).next().map(|(exponents, _)| exponents);
            PyTuple::new(own.py(), highest.unwrap_or_else(|| vec![0; f.ring.variables().len()]))
        })
    }

    /// The exponents and the coefficient of the highest term.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (3 * x * y + y**5).LT()
    /// ((1, 1), 3)
    #[pyo3(name = "LT")]
    fn leading_term<'py>(
        own: &Bound<'py, Self>,
    ) -> PyResult<(Bound<'py, PyTuple>, Bound<'py, PyAny>)> {
        Ok((PyMPolynomial::leading_monomial(own)?, PyMPolynomial::leading_coefficient(own)?))
    }

    /// The sums of all terms with the same total degree, from the highest degree down.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 + x + x*y).homogeneous_parts()
    /// [x**2 + x*y, x]
    fn homogeneous_parts<'py>(own: &Bound<'py, Self>) -> PyResult<Bound<'py, PyList>> {
        with_several!(value(own), f => {
            let parts = f.ring.homogeneous_parts(&f.value).into_iter().map(|(_, part)| part);
            wrap_all(own.py(), f, parts)
        })
    }

    /// The derivative with respect to a variable.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 * y**3).derivative(y)
    /// 3*x**2*y**2
    #[pyo3(signature = (x=None))]
    fn derivative<'py>(own: &Bound<'py, Self>, x: Option<&Bound<'py, PyAny>>) -> Answer<'py> {
        with_several!(value(own), f => {
            let place = place(&*f.ring, f.ring.variables(), x)?;
            wrap(own.py(), f.with(f.ring.derivative(&f.value, place).map_err(Failure)?))
        })
    }

    /// The derivative with respect to a variable, by the name that it has in SymPy.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 * y**3).diff(x)
    /// 2*x*y**3
    #[pyo3(signature = (x=None))]
    fn diff<'py>(own: &Bound<'py, Self>, x: Option<&Bound<'py, PyAny>>) -> Answer<'py> {
        PyMPolynomial::derivative(own, x)
    }

    /// The integral with respect to a variable, without a constant. Over ZZ it has fractions.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 * y).integral(y)
    /// x**2*y**2/2
    #[pyo3(signature = (x=None, **limits))]
    fn integral<'py>(
        own: &Bound<'py, Self>,
        x: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        let ring = with_quotients(&ring_of(value(own))).map_err(Failure)?;
        with_several!(&convert(value(own), &ring).map_err(Failure)?, f => {
            let place = place(&*f.ring, f.ring.variables(), x)?;
            wrap(py, f.with(run(py, limits, |limits| f.ring.integral(&f.value, place, limits))?))
        })
    }

    /// The quotient and the remainder of a division by a polynomial, or the quotients and the remainder of
    /// a division by a list of them. No term of the remainder is a multiple of the highest term of one of
    /// them.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 + y).div(x - y), (x**2 + y).div([x, y])
    /// ((x + y, y**2 + y), ([x, 1], 0))
    #[pyo3(signature = (divisors, **limits))]
    fn div<'py>(
        own: &Bound<'py, Self>,
        divisors: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<(Bound<'py, PyAny>, Bound<'py, PyAny>)> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        let is_list = divisors.is_instance_of::<PyList>() || divisors.is_instance_of::<PyTuple>();
        let list: Vec<Bound<'_, PyAny>> =
            if is_list { divisors.extract()? } else { vec![divisors.clone()] };
        let list = list.iter().map(read_value).collect::<PyResult<Vec<_>>>()?;
        let mut ring = ring_of(value(own));
        for divisor in &list {
            ring = common(&ring, &ring_of(divisor)).map_err(Failure)?;
        }
        with_several!(&convert(value(own), &ring).map_err(Failure)?, f => {
            let divisors = list.iter().map(|g| f.ring.take(g)).collect::<Result<Vec<_>>>();
            let divisors = divisors.map_err(Failure)?;
            let (quotients, rest) =
                run(py, limits, |limits| f.ring.div_rem_by_all(&f.value, &divisors, limits))?;
            let quotients = wrap_all(py, f, quotients)?;
            let quotients = if is_list { quotients.into_any() } else { quotients.get_item(0)? };
            Ok((quotients, wrap(py, f.with(rest))?))
        })
    }

    /// Quotient and rest as polynomials in `x`, with everything else in the coefficients. Without `x` it is
    /// the first variable. The division goes on for as long as the highest coefficient can be divided.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 * y + 1).div_in(x + y), (x**2 + 1).div_in(2 * x - 4)
    /// ((x*y - y**2, y**3 + 1), (0, x**2 + 1))
    #[pyo3(signature = (divisor, x=None, **limits))]
    fn div_in<'py>(
        own: &Bound<'py, Self>,
        divisor: &Bound<'py, PyAny>,
        x: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<(Bound<'py, PyAny>, Bound<'py, PyAny>)> {
        divided(own, divisor, x, limits, false)
    }

    /// Quotient and rest of the polynomial times c**(a - b + 1), where c is the highest coefficient of the
    /// divisor and a and b are the degrees in `x`. This division always works.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 + 1).pdiv(2 * x - 4), (x**2 + 1).pdiv(x * y + 1)
    /// ((2*x + 4, 20), (x*y - 1, y**2 + 1))
    #[pyo3(signature = (divisor, x=None, **limits))]
    fn pdiv<'py>(
        own: &Bound<'py, Self>,
        divisor: &Bound<'py, PyAny>,
        x: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<(Bound<'py, PyAny>, Bound<'py, PyAny>)> {
        divided(own, divisor, x, limits, true)
    }

    /// The whole numbers a from 0 up for which f and g(x + a) have a common factor with `x` in it. Without
    /// `g` it is about f itself, and without `x` about the first variable.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> sorted(((x + y) * (x + y + 3)).dispersionset())
    /// [0, 3]
    #[pyo3(signature = (g=None, x=None, **limits))]
    fn dispersionset<'py>(
        own: &Bound<'py, Self>,
        g: Option<&Bound<'py, PyAny>>,
        x: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PySet>> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        let [f, g] = both(own, g.unwrap_or(own.as_any()))?;
        let (f, g) = (with_integers(&f)?, with_integers(&g)?);
        let place = place(&*f.ring, f.ring.variables(), x)?;
        let work = |limits: &Limits| f.ring.dispersions(&f.value, &g.value, place, limits);
        let shifts = run(py, limits, work)?;
        PySet::new(py, shifts.iter().map(|a| write_integer(py, a)).collect::<PyResult<Vec<_>>>()?)
    }

    /// The greatest common divisor. Over a field its leading coefficient is 1, over ZZ it is positive.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (4 * x**2 - 4 * y**2).gcd(2 * x * y + 2 * y**2)
    /// 2*x + 2*y
    #[pyo3(signature = (other, **limits))]
    pub fn gcd<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, [a, b], limits) = (own.py(), both(own, other)?, read_limits(limits)?);
        with_several!(&a, a => {
            let two = [a.value.clone(), same(a, &b).clone()];
            wrap(py, a.with(run(py, limits, |limits| Factors::gcd(&a.ring, &two, limits))?))
        })
    }

    /// The greatest common divisor, and both polynomials divided by it.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 - y**2).cofactors(x * y + y**2)
    /// (x + y, x - y, y)
    #[pyo3(signature = (other, **limits))]
    fn cofactors<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyTuple>> {
        let (py, [a, b], limits) = (own.py(), both(own, other)?, read_limits(limits)?);
        with_several!(&a, a => {
            let two = [a.value.clone(), same(a, &b).clone()];
            let parts = run(py, limits, |limits| Factors::cofactors(&a.ring, &two, limits))?;
            Ok(wrap_all(py, a, parts)?.to_tuple())
        })
    }

    /// The least common multiple.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x * y).lcm(x**2)
    /// x**2*y
    #[pyo3(signature = (other, **limits))]
    pub fn lcm<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, [a, b], limits) = (own.py(), both(own, other)?, read_limits(limits)?);
        with_several!(&a, a => {
            let two = [a.value.clone(), same(a, &b).clone()];
            wrap(py, a.with(run(py, limits, |limits| Factors::lcm(&a.ring, &two, limits))?))
        })
    }

    /// The polynomial divided by its leading coefficient.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (2 * x + y).monic()
    /// x + y/2
    fn monic<'py>(own: &Bound<'py, Self>) -> Answer<'py> {
        let ring = with_quotients(&ring_of(value(own))).map_err(Failure)?;
        with_several!(&convert(value(own), &ring).map_err(Failure)?, f => {
            let Some(top) = f.value.coefficients().first() else { return wrap(own.py(), f.with(f.value.clone())) };
            let top = f.ring.constant(top.clone());
            wrap(own.py(), f.with(f.ring.divide(&f.value, &top).map_err(Failure)?))
        })
    }

    /// The content and the primitive part: the largest number that divides all coefficients, and the
    /// polynomial divided by it.
    ///
    /// >>> from sorrel import QQ, ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (4*x - 6*y).primitive(), (QQ(2, 3)*x + QQ(4, 9)*y).primitive()
    /// ((2, 2*x - 3*y), (QQ(2, 9), 3*x + 2*y))
    fn primitive<'py>(own: &Bound<'py, Self>) -> PyResult<(Bound<'py, PyAny>, Bound<'py, PyAny>)> {
        let py = own.py();
        with_several!(value(own), f => {
            let (content, rest) = Factors::primitive(&*f.ring, &f.value).map_err(Failure)?;
            Ok((number(py, f.ring.base(), &content)?, wrap(py, f.with(rest))?))
        })
    }

    /// The largest number that divides all coefficients. With a variable, the greatest common divisor of
    /// the coefficients of all its powers, which are polynomials in the other variables.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> f = 4 * x**2 * y + 6 * x * y**2
    /// >>> f.content(), f.content(x)
    /// (2, 2*y)
    #[pyo3(signature = (x=None, **limits))]
    fn content<'py>(
        own: &Bound<'py, Self>,
        x: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        if x.is_none() { Ok(PyMPolynomial::primitive(own)?.0) } else { split_in(own, x, limits, 0) }
    }

    /// The polynomial divided by its content.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> f = 4 * x**2 * y + 6 * x * y**2
    /// >>> f.primitive_part(), f.primitive_part(x)
    /// (2*x**2*y + 3*x*y**2, 2*x**2 + 3*x*y)
    #[pyo3(signature = (x=None, **limits))]
    fn primitive_part<'py>(
        own: &Bound<'py, Self>,
        x: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        if x.is_none() { Ok(PyMPolynomial::primitive(own)?.1) } else { split_in(own, x, limits, 1) }
    }

    /// The resultant with respect to a variable, which is a polynomial in the others. It is 0 where both
    /// polynomials have a common root.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 + y**2 - 1).resultant(x - y, x)
    /// 2*y**2 - 1
    #[pyo3(signature = (other, x=None, **limits))]
    pub fn resultant<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        x: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, [a, b], limits) = (own.py(), both(own, other)?, read_limits(limits)?);
        with_several!(&a, a => {
            let place = place(&*a.ring, a.ring.variables(), x)?;
            let two = [a.value.clone(), same(a, &b).clone()];
            let answer = run(py, limits, |limits| Factors::resultant(&a.ring, &two, place, limits));
            wrap(py, a.with(answer?))
        })
    }

    /// The subresultants with respect to a variable: both polynomials, and then multiples of the
    /// remainders in Euclid's algorithm that need no fractions.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 * y + x * y).subresultants(x + y, x)
    /// [x**2*y + x*y, x + y, y**3 - y**2]
    #[pyo3(signature = (other, x=None, **limits))]
    fn subresultants<'py>(
        own: &Bound<'py, Self>,
        other: &Bound<'py, PyAny>,
        x: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyList>> {
        let (py, [a, b], limits) = (own.py(), both(own, other)?, read_limits(limits)?);
        with_several!(&a, a => {
            let place = place(&*a.ring, a.ring.variables(), x)?;
            let two = [a.value.clone(), same(a, &b).clone()];
            let answer = run(py, limits, |limits| Factors::subresultants(&a.ring, &two, place, limits));
            wrap_all(py, a, answer?)
        })
    }

    /// The discriminant with respect to a variable, which is a polynomial in the others. It is 0 where
    /// the polynomial has a multiple root.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, b, c = ZZ["x", "b", "c"].gens()
    /// >>> (x**2 + b * x + c).discriminant(x)
    /// b**2 - 4*c
    #[pyo3(signature = (x=None, **limits))]
    fn discriminant<'py>(
        own: &Bound<'py, Self>,
        x: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_several!(value(own), f => {
            let place = place(&*f.ring, f.ring.variables(), x)?;
            let answer = run(py, limits, |limits| Factors::discriminant(&f.ring, &f.value, place, limits));
            wrap(py, f.with(answer?))
        })
    }

    /// The factors that have no factors of their own, with their exponents, and the number that is left,
    /// as SymPy's `factor_list` gives them. Over the fractions the factors have integers as their
    /// coefficients. It is there over the integers and the fractions.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (2 * y - 2 * x**2 * y).factor_list()
    /// (-2, [(y, 1), (x - 1, 1), (x + 1, 1)])
    #[pyo3(signature = (**limits))]
    fn factor_list<'py>(
        own: &Bound<'py, Self>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Pairs<'py>> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_several!(value(own), f => {
            let found = run(py, limits, |limits| Factors::factor_list(&*f.ring, &f.value, limits))?;
            pairs(py, f, found)
        })
    }

    /// The factors as a Factorization, as for polynomials in one variable: it is shown as the product,
    /// and it behaves as the list of pairs (factor, exponent) that `factor_list` gives.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> f = 2 * y - 2 * x**2 * y
    /// >>> factors = f.factor()
    /// >>> factors, factors.unit, factors[0], factors.product() == f
    /// (-2 * y * (x - 1) * (x + 1), -2, (y, 1), True)
    #[pyo3(signature = (**limits))]
    fn factor(
        own: &Bound<'_, Self>,
        limits: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<PyFactorization> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_several!(value(own), f => {
            let found = run(py, limits, |limits| Factors::factor_list(&*f.ring, &f.value, limits))?;
            factorization(py, f, found)
        })
    }

    /// The square-free factorisation as SymPy's `sqf_list` gives it: the number that is left, and one
    /// part without square factors for each exponent, from the lowest one on. The parts that are 1 are
    /// left out unless `all` is true. Over the fractions each part has 1 as its leading coefficient.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (3 * x * y**2 * (x + y)**2).sqf_list()
    /// (3, [(x, 1), (x*y + y**2, 2)])
    #[pyo3(signature = (all=false, **limits))]
    fn sqf_list<'py>(
        own: &Bound<'py, Self>,
        all: bool,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Pairs<'py>> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_several!(value(own), f => {
            let mut found = run(py, limits, |limits| Factors::sqf_list(&*f.ring, &f.value, limits))?;
            if all {
                with_ones(&f.ring, &mut found.factors);
            }
            pairs(py, f, found)
        })
    }

    /// The polynomial without its square factors, which is the product of its square-free parts, as
    /// SymPy's `sqf_part` gives it.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (6 * x**2 * y * (x - y)**3).sqf_part()
    /// x**2*y - x*y**2
    #[pyo3(signature = (**limits))]
    fn sqf_part<'py>(own: &Bound<'py, Self>, limits: Option<&Bound<'py, PyDict>>) -> Answer<'py> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_several!(value(own), f => {
            let ring = &*f.ring;
            let part = run(py, limits, |limits| {
                let found = Factors::sqf_list(ring, &f.value, limits)?;
                let mut product = if f.value.is_empty() { ring.zero() } else { ring.one() };
                for (g, _) in &found.factors {
                    product = ring.multiply(&product, g, limits)?;
                }
                Ok(product)
            })?;
            wrap(py, f.with(part))
        })
    }

    /// Whether no factor comes twice. That is so for 0, as in SymPy and FLINT.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 - y**2).is_sqf(), (x**2 * y).is_sqf()
    /// (True, False)
    #[pyo3(signature = (**limits))]
    fn is_sqf(own: &Bound<'_, Self>, limits: Option<&Bound<'_, PyDict>>) -> PyResult<bool> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_several!(value(own), f => {
            let found = run(py, limits, |limits| Factors::sqf_list(&*f.ring, &f.value, limits))?;
            Ok(found.factors.iter().all(|(_, e)| *e == 1))
        })
    }

    /// Whether this can't be written as a product of two polynomials that aren't numbers. As in SymPy,
    /// numbers count as irreducible, and the content of the coefficients doesn't count.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 + y**2).is_irreducible(), (x**2 - y**2).is_irreducible()
    /// (True, False)
    #[pyo3(signature = (**limits))]
    fn is_irreducible(own: &Bound<'_, Self>, limits: Option<&Bound<'_, PyDict>>) -> PyResult<bool> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_several!(value(own), f => {
            let found = run(py, limits, |limits| Factors::factor_list(&*f.ring, &f.value, limits))?;
            Ok(matches!(found.factors[..], [] | [(_, 1)]))
        })
    }

    /// The value for a number in the place of one variable, or of several ones from a dict or a list of
    /// pairs. It is a polynomial in the other variables, or a number when none is left.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y, z = ZZ["x", "y", "z"].gens()
    /// >>> f = x**2 * y + z
    /// >>> f.evaluate(x, 3), f.evaluate({x: 3, y: 2}), f.evaluate([(x, 3), (y, 2), (z, 1)])
    /// (9*y + z, z + 18, 19)
    #[pyo3(signature = (x, a=None, **limits))]
    fn evaluate<'py>(
        own: &Bound<'py, Self>,
        x: &Bound<'py, PyAny>,
        a: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let places = read_places(value(own), x, a)?;
        evaluated(own.py(), value(own), &places, &read_limits(limits)?)
    }

    /// The value for numbers or polynomials in the places of the variables. When they are fewer than the
    /// variables, they belong to the first ones.
    ///
    /// >>> from sorrel import QQ
    /// >>> x, y = QQ["x", "y"].gens()
    /// >>> f = x**2 + y
    /// >>> f(3, QQ(1, 2)), f(3), f(y, x), f(x + y, 1)
    /// (QQ(19, 2), y + 9, x + y**2, x**2 + 2*x*y + y**2 + 1)
    #[pyo3(signature = (*values, **limits))]
    pub fn __call__<'py>(
        own: &Bound<'py, Self>,
        values: &Bound<'py, PyTuple>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let values = values.iter().map(|x| read_value(&x)).collect::<PyResult<Vec<_>>>()?;
        let count = with_several!(value(own), f => f.ring.variables().len());
        if values.is_empty() || values.len() > count {
            let why = format!("there are {} values for {count} variables", values.len());
            return Err(PyTypeError::new_err(why));
        }
        let (py, limits) = (own.py(), read_limits(limits)?);
        let places: Places = values.into_iter().enumerate().collect();
        if places.iter().all(|(_, value)| is_number(value)) {
            return evaluated(py, value(own), &places, &limits);
        }
        if places.len() < count {
            return wrap(py, substituted(py, value(own), &places, &limits)?);
        }
        // No variable of this polynomial is left, so only the rings of the values count.
        let (base, ..) = each!(AnyRing, &ring_of(value(own)), ring => ring.parts());
        let mut ring = base;
        for (_, value) in &places {
            ring = common(&ring, &ring_of(value)).map_err(Failure)?;
        }
        let values: Vec<Value> = places.into_iter().map(|(_, value)| value).collect();
        let several = with_terms(&ring)?;
        let answer = composed(value(own), &several, &values, py, limits)?;
        wrap(py, convert(&answer, &ring).map_err(Failure)?)
    }

    /// The polynomial with a number or another polynomial in the place of one variable, or of several ones
    /// from a dict or a list of pairs, all at once. It stays in its ring if the values are there, too.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> f = x**2 + y
    /// >>> f.subs(x, 3), f.subs(x, x + y), f.subs({x: y, y: x})
    /// (y + 9, x**2 + 2*x*y + y**2 + y, x + y**2)
    #[pyo3(signature = (x, a=None, **limits))]
    fn subs<'py>(
        own: &Bound<'py, Self>,
        x: &Bound<'py, PyAny>,
        a: Option<&Bound<'py, PyAny>>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let places = read_places(value(own), x, a)?;
        wrap(own.py(), substituted(own.py(), value(own), &places, &read_limits(limits)?)?)
    }

    /// The polynomial written with the elementary symmetric polynomials.
    ///
    /// The answer has three parts: a polynomial p, a rest, and what each variable stands for in p. The
    /// rest is 0 if this polynomial is symmetric.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x**2 + y**2).symmetrize()
    /// (x**2 - 2*y, 0, [(x, x + y), (y, x*y)])
    /// >>> (x**2 - y**2).symmetrize()
    /// (x**2 - 2*y, -2*y**2, [(x, x + y), (y, x*y)])
    #[pyo3(signature = (**limits))]
    fn symmetrize<'py>(
        own: &Bound<'py, Self>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<(Bound<'py, PyAny>, Bound<'py, PyAny>, Bound<'py, PyList>)> {
        let (py, limits) = (own.py(), read_limits(limits)?);
        with_several!(value(own), f => {
            let count = f.ring.variables().len();
            let work = |limits: &Limits| {
                let parts = f.ring.symmetrize(&f.value, limits)?;
                let stands_for = (0..count).map(|i| f.ring.symmetric_poly(i + 1, limits));
                Ok((parts, stands_for.collect::<Result<Vec<_>>>()?))
            };
            let ((p, rest), stands_for) = run(py, limits, work)?;
            let pairs = f.ring.generators().into_iter().zip(stands_for);
            let pairs = pairs.map(|(x, s)| Ok((wrap(py, f.with(x))?, wrap(py, f.with(s))?)));
            let pairs = PyList::new(py, pairs.collect::<PyResult<Vec<_>>>()?)?;
            Ok((wrap(py, f.with(p))?, wrap(py, f.with(rest))?, pairs))
        })
    }

    fn __getitem__<'py>(own: &Bound<'py, Self>, monomial: &Bound<'py, PyAny>) -> Answer<'py> {
        PyMPolynomial::coefficient(own, monomial)
    }
    fn __iter__<'py>(own: &Bound<'py, Self>) -> PyResult<Bound<'py, PyIterator>> {
        PyMPolynomial::terms(own)?.try_iter()
    }
    /// How many terms there are.
    fn __len__(own: &Bound<'_, Self>) -> usize {
        with_several!(value(own), f => f.value.len())
    }
}

/// The content with respect to a variable, or what is left without it.
fn split_in<'py>(
    own: &Bound<'py, PyMPolynomial>,
    x: Option<&Bound<'py, PyAny>>,
    limits: Option<&Bound<'py, PyDict>>,
    part: usize,
) -> Answer<'py> {
    let (py, limits) = (own.py(), read_limits(limits)?);
    with_several!(value(own), f => {
        let place = place(&*f.ring, f.ring.variables(), x)?;
        let parts = run(py, limits, |limits| Factors::primitive_in(&f.ring, &f.value, place, limits))?;
        wrap(py, f.with(parts[part].clone()))
    })
}

/// Quotient and rest with respect to one variable. With `is_pseudo`, the polynomial is multiplied first, so
/// that all coefficients can be divided.
fn divided<'py>(
    own: &Bound<'py, PyMPolynomial>,
    divisor: &Bound<'py, PyAny>,
    x: Option<&Bound<'py, PyAny>>,
    limits: Option<&Bound<'py, PyDict>>,
    is_pseudo: bool,
) -> PyResult<(Bound<'py, PyAny>, Bound<'py, PyAny>)> {
    let (py, [a, b], limits) = (own.py(), both(own, divisor)?, read_limits(limits)?);
    with_several!(&a, a => {
        let (place, b) = (place(&*a.ring, a.ring.variables(), x)?, same(a, &b));
        let (quotient, rest) = run(py, limits, |limits| match is_pseudo {
            true => a.ring.pseudo_div_rem(&a.value, b, place, limits),
            false => a.ring.div_rem_partly(&a.value, b, place, limits),
        })?;
        Ok((wrap(py, a.with(quotient))?, wrap(py, a.with(rest))?))
    })
}

/// The polynomial times a number that makes all coefficients integers.
fn with_integers(f: &Value) -> PyResult<Element<MPolyRing<Integers>>> {
    match f {
        Value::IntegerSeveral(f) => Ok(f.clone()),
        Value::RationalSeveral(f) => {
            let names = f.ring.variables();
            let ring = MPolyRing::new(ZZ, names, f.ring.order()).map_err(Failure)?;
            let (_, whole) = f.ring.primitive_part(&f.value);
            let number = |c: &Fraction| ZZ.accept(&Plain::Fraction(c.clone()));
            let value = ring.convert(&f.ring, &whole, number).map_err(Failure)?;
            Ok(Element { ring: Arc::new(ring), value })
        }
        _ => with_several!(f, f => Err(Failure(refusal(&f.ring, "dispersions")).into())),
    }
}

/// The polynomial with numbers in the places of some variables, which are gone then.
fn evaluated<'py>(py: Python<'py>, f: &Value, places: &Places, limits: &Limits) -> Answer<'py> {
    if let Some((_, value)) = places.iter().find(|(_, value)| !is_number(value)) {
        let text = each!(Value, value, x => x.ring.text(&x.value));
        let why = format!("{text} is a polynomial. Write subs instead of evaluate to put it in");
        return Err(PyTypeError::new_err(why));
    }
    let value = with_numbers(f, places, py, limits)?;
    let ring = without(&ring_of(&value), places)?;
    wrap(py, convert(&value, &ring).map_err(Failure)?)
}

/// The polynomial with numbers or polynomials in the places of some variables, in a ring that has all
/// variables.
fn substituted(py: Python<'_>, f: &Value, places: &Places, limits: &Limits) -> PyResult<Value> {
    let (numbers, others): (Places, Places) =
        places.iter().cloned().partition(|(_, value)| is_number(value));
    // Numbers have no variables, so they can go first. That is fast and makes the rest shorter.
    let f = with_numbers(f, &numbers, py, limits)?;
    if others.is_empty() {
        return Ok(f);
    }
    let mut ring = ring_of(&f);
    for (_, value) in &others {
        ring = common(&ring, &ring_of(value)).map_err(Failure)?;
    }
    let mut values: Vec<Value> = with_several!(&f, f => {
        f.ring.generators().into_iter().map(|x| f.with(x)).collect()
    });
    // When a variable comes twice, its first value counts, as with numbers.
    others.into_iter().rev().for_each(|(i, value)| values[i] = value);
    composed(&f, &ring, &values, py, limits.clone())
}

/// The ring in the same variables whose polynomials are lists of terms.
pub fn with_terms(ring: &AnyRing) -> PyResult<AnyRing> {
    let (base, _, variables) = each!(AnyRing, ring, ring => ring.parts());
    let variables = match variables {
        Variables::One(x) => Variables::Several(vec![x], sorrel_mpoly::Order::Lex),
        others => others,
    };
    Ok(each!(AnyRing, &base, base => base.polynomials(&variables)).map_err(Failure)?)
}
