//! Factoring polynomials in one variable, and the class for what it gives.

use crate::convert::{Convert, Numbers};
use crate::element::{Answer, whole_argument, wrap};
use crate::errors::Failure;
use crate::polynomial::{constant, refusal};
use crate::ring::{PyRing, check_name};
use crate::rings::{Element, Listed};
use crate::work::{read_limits, run};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyIterator, PyList, PyTuple};
use sorrel_base::{Error, Limits, Result};
use sorrel_factor::Factorization;
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_int::Integer;
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{
    Integers, LongPrimeField, LongResiduesModN, PrimeField, QQ, Rationals, ResiduesModN, Ring, ZZ,
};
use std::sync::Arc;

/// What only some rings can do with the factors of polynomials. The versions here refuse by name.
pub trait Factors: Numbers {
    fn factor(ring: &PolyRing<Self>, _: &Poly<Self>, _: &Limits) -> Result<Factorization<Self>> {
        Err(refusal(ring, "factoring"))
    }
    /// The square-free factorisation, with the parts in the form that SymPy gives them.
    fn square_free(
        ring: &PolyRing<Self>,
        _: &Poly<Self>,
        _: &Limits,
    ) -> Result<Factorization<Self>> {
        Err(refusal(ring, "square-free factorisation"))
    }
    fn roots(
        ring: &PolyRing<Self>,
        _: &Poly<Self>,
        _: &Limits,
    ) -> Result<Vec<(Self::Element, usize)>> {
        Err(refusal(ring, "roots"))
    }
    fn is_irreducible(ring: &PolyRing<Self>, _: &Poly<Self>, _: &Limits) -> Result<bool> {
        Err(refusal(ring, "the test for factors"))
    }
    fn is_cyclotomic(ring: &PolyRing<Self>, _: &Poly<Self>, _: &Limits) -> Result<bool> {
        Err(refusal(ring, "the test for cyclotomic polynomials"))
    }
}

impl Factors for ResiduesModN {}
impl Factors for LongResiduesModN {}

macro_rules! by_factors {
    () => {
        fn factor(
            ring: &PolyRing<Self>,
            f: &Poly<Self>,
            limits: &Limits,
        ) -> Result<Factorization<Self>> {
            sorrel_factor::factor(ring, f, limits)
        }
        fn roots(
            ring: &PolyRing<Self>,
            f: &Poly<Self>,
            limits: &Limits,
        ) -> Result<Vec<(Self::Element, usize)>> {
            sorrel_factor::roots(ring, f, limits)
        }
        fn is_irreducible(ring: &PolyRing<Self>, f: &Poly<Self>, limits: &Limits) -> Result<bool> {
            sorrel_factor::is_irreducible(ring, f, limits)
        }
    };
}

macro_rules! finite_fields {
    ($($field:ty),*) => {$(
        impl Factors for $field {
            by_factors!();
            fn square_free(
                ring: &PolyRing<Self>,
                f: &Poly<Self>,
                limits: &Limits,
            ) -> Result<Factorization<Self>> {
                sorrel_factor::square_free(ring, f, limits)
            }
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

impl Factors for Integers {
    by_factors!();
    fn square_free(
        ring: &PolyRing<Self>,
        f: &Poly<Self>,
        limits: &Limits,
    ) -> Result<Factorization<Self>> {
        sorrel_factor::square_free(ring, f, limits)
    }
    fn is_cyclotomic(_: &PolyRing<Self>, f: &Poly<Self>, limits: &Limits) -> Result<bool> {
        sorrel_factor::is_cyclotomic(f, limits)
    }
}

impl Factors for Rationals {
    by_factors!();
    /// SymPy gives the parts over QQ with 1 as their highest coefficient, unlike the factors.
    fn square_free(
        ring: &PolyRing<Self>,
        f: &Poly<Self>,
        limits: &Limits,
    ) -> Result<Factorization<Self>> {
        let parts = sorrel_factor::square_free(ring, f, limits)?;
        let mut unit = parts.unit;
        let mut monic = Vec::with_capacity(parts.factors.len());
        for (part, exponent) in parts.factors {
            let top = part.last().cloned().unwrap_or_else(|| QQ.one());
            unit = QQ.mul(&unit, &QQ.power(&top, u64::try_from(exponent).unwrap_or(u64::MAX)));
            monic.push((ring.monic(&part), exponent));
        }
        Ok(Factorization { unit, factors: monic })
    }
    /// A cyclotomic polynomial has integer coefficients.
    fn is_cyclotomic(_: &PolyRing<Self>, f: &Poly<Self>, limits: &Limits) -> Result<bool> {
        let whole: Option<Vec<Integer>> = f.iter().map(|c| c.to_integer().cloned()).collect();
        whole.map_or(Ok(false), |f| sorrel_factor::is_cyclotomic(&f, limits))
    }
}

/// A polynomial as a unit times powers of polynomials that have no factors of their own.
///
/// It behaves as a list of the pairs (factor, exponent), and it is shown as the product, which can be
/// pasted back.
///
/// >>> from sorrel import ZZ
/// >>> x = ZZ["x"].gen()
/// >>> factors = (-2 * x**4 - 2 * x**3).factor()
/// >>> factors
/// -2 * (x + 1) * x**3
/// >>> factors.unit, len(factors), factors[1], [exponent for _, exponent in factors]
/// (-2, 2, (x, 3), [1, 3])
#[pyclass(name = "Factorization", module = "sorrel", frozen)]
pub struct PyFactorization {
    /// The ring of the polynomials, for the product when there are no factors.
    ring: Py<PyRing>,
    unit: Py<PyAny>,
    pairs: Py<PyList>,
    text: String,
}

impl PyFactorization {
    fn new<R: Factors>(
        py: Python<'_>,
        f: &Element<PolyRing<R>>,
        factors: Factorization<R>,
    ) -> PyResult<PyFactorization>
    where
        PolyRing<R>: Listed<Element = Poly<R>> + Convert,
    {
        let text = product_text(&f.ring, &factors);
        let ring = Py::new(py, PyRing(Listed::any(Arc::clone(&f.ring))))?;
        let (unit, pairs) = unit_and_pairs(py, f, factors)?;
        Ok(PyFactorization { ring, unit: unit.unbind(), pairs: pairs.unbind(), text })
    }

    /// A factorisation from its parts, for the polynomials in several variables: their ring, the unit,
    /// the list of pairs (factor, exponent) and the product as Python code.
    pub fn from_parts(ring: Py<PyRing>, unit: Py<PyAny>, pairs: Py<PyList>, text: String) -> Self {
        PyFactorization { ring, unit, pairs, text }
    }
}

#[pymethods]
impl PyFactorization {
    /// What is left when the factors are taken out: a number.
    ///
    /// >>> from sorrel import QQ
    /// >>> QQ["x"]([0, 1, QQ(1, 2)]).factor().unit
    /// QQ(1, 2)
    #[getter]
    fn unit(&self, py: Python<'_>) -> Py<PyAny> {
        self.unit.clone_ref(py)
    }

    /// The unit times the factors to their powers, which is the polynomial that was factored.
    ///
    /// >>> from sorrel import GF
    /// >>> f = GF(7)["x"]([5, 0, 2])
    /// >>> f.factor(), f.factor().product() == f
    /// (2 * (x + 1) * (x + 6), True)
    fn product<'py>(&self, py: Python<'py>) -> Answer<'py> {
        let mut product = self.ring.bind(py).call1((self.unit.bind(py),))?;
        for pair in self.pairs.bind(py) {
            let (factor, exponent): (Bound<'py, PyAny>, u64) = pair.extract()?;
            product = product.mul(factor.pow(exponent, py.None())?)?;
        }
        Ok(product)
    }

    fn __len__(&self, py: Python<'_>) -> usize {
        self.pairs.bind(py).len()
    }
    fn __getitem__<'py>(&self, place: &Bound<'py, PyAny>) -> Answer<'py> {
        self.pairs.bind(place.py()).as_any().get_item(place)
    }
    fn __iter__<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyIterator>> {
        self.pairs.bind(py).as_any().try_iter()
    }
    fn __repr__(&self) -> String {
        self.text.clone()
    }
}

/// The unit and the list of pairs (factor, exponent) for Python.
fn unit_and_pairs<'py, R: Factors>(
    py: Python<'py>,
    f: &Element<PolyRing<R>>,
    factors: Factorization<R>,
) -> PyResult<(Bound<'py, PyAny>, Bound<'py, PyList>)>
where
    PolyRing<R>: Listed<Element = Poly<R>>,
{
    let unit = wrap(py, constant(f.ring.base(), factors.unit))?;
    let pair = |(g, exponent): (Poly<R>, usize)| (wrap(py, f.with(g))?, exponent).into_pyobject(py);
    let pairs = factors.factors.into_iter().map(pair).collect::<PyResult<Vec<_>>>()?;
    Ok((unit, PyList::new(py, pairs)?))
}

/// The product as Python code, such as `-2 * (x + 1) * x**3`.
fn product_text<R: Factors>(ring: &PolyRing<R>, factors: &Factorization<R>) -> String
where
    PolyRing<R>: Convert<Element = Poly<R>>,
{
    let unit = ring.show_element(&ring.constant(factors.unit.clone()));
    let powers: Vec<String> =
        factors.factors.iter().map(|(g, e)| power_text(ring, g, *e)).collect();
    if powers.is_empty() {
        return unit;
    }
    let product = powers.join(" * ");
    match unit.as_str() {
        "1" => product,
        "-1" => format!("-{product}"),
        // Such as a + 1 in a field with p**k elements, which may have its brackets already.
        _ if !unit.starts_with('(') && (unit.contains(" + ") || unit.contains(" - ")) => {
            format!("({unit}) * {product}")
        }
        _ => format!("{unit} * {product}"),
    }
}

/// A factor to a power as Python code. Only the variable itself needs no brackets.
fn power_text<R: Factors>(ring: &PolyRing<R>, g: &Poly<R>, exponent: usize) -> String
where
    PolyRing<R>: Convert<Element = Poly<R>>,
{
    let text = ring.show_element(g);
    let text = if text == ring.variable() { text } else { format!("({text})") };
    if exponent == 1 { text } else { format!("{text}**{exponent}") }
}

/// What `f.factor()` gives.
pub fn factorization<R: Factors>(
    py: Python<'_>,
    f: &Element<PolyRing<R>>,
    limits: Limits,
) -> PyResult<PyFactorization>
where
    PolyRing<R>: Listed<Element = Poly<R>> + Convert,
{
    let factors = run(py, limits, |limits| R::factor(&f.ring, &f.value, limits))?;
    PyFactorization::new(py, f, factors)
}

/// The tuple `(unit, [(factor, exponent), ...])` of SymPy, for the factors or for the square-free
/// parts.
pub fn listed<'py, R: Factors>(
    py: Python<'py>,
    f: &Element<PolyRing<R>>,
    limits: Limits,
    is_square_free: bool,
) -> PyResult<Bound<'py, PyTuple>>
where
    PolyRing<R>: Listed<Element = Poly<R>>,
{
    let factors = run(py, limits, |limits| {
        if is_square_free {
            R::square_free(&f.ring, &f.value, limits)
        } else {
            R::factor(&f.ring, &f.value, limits)
        }
    })?;
    let (unit, pairs) = unit_and_pairs(py, f, factors)?;
    PyTuple::new(py, [unit, pairs.into_any()])
}

/// The product of the square-free parts: f without its square factors. It is 0 for 0.
pub fn square_free_part<R: Factors>(
    py: Python<'_>,
    f: &Element<PolyRing<R>>,
    limits: Limits,
) -> PyResult<Poly<R>> {
    let ring = &f.ring;
    run(py, limits, |limits| {
        let parts = R::square_free(ring, &f.value, limits)?;
        let start = if f.value.is_empty() { ring.zero() } else { ring.one() };
        parts
            .factors
            .iter()
            .try_fold(start, |product, (part, _)| ring.multiply(&product, part, limits))
    })
}

/// Whether no factor comes twice. That is so for 0, as in SymPy and FLINT.
pub fn is_square_free<R: Factors>(
    py: Python<'_>,
    f: &Element<PolyRing<R>>,
    limits: Limits,
) -> PyResult<bool> {
    run(py, limits, |limits| {
        let parts = R::square_free(&f.ring, &f.value, limits)?;
        Ok(parts.factors.iter().all(|(_, exponent)| *exponent == 1))
    })
}

/// The roots in the ring of the coefficients, the smallest first, each with its multiplicity.
pub fn roots<'py, R: Factors>(
    py: Python<'py>,
    f: &Element<PolyRing<R>>,
    limits: Limits,
) -> PyResult<Bound<'py, PyDict>> {
    let found = run(py, limits, |limits| R::roots(&f.ring, &f.value, limits))?;
    let (base, roots) = (Arc::new(f.ring.base().clone()), PyDict::new(py));
    for (root, multiplicity) in found {
        let root = Listed::keep(Element { ring: Arc::clone(&base), value: root });
        roots.set_item(wrap(py, root)?, multiplicity)?;
    }
    Ok(roots)
}

/// The n-th cyclotomic polynomial over ZZ: the one whose roots are the complex numbers of order n.
///
/// >>> from sorrel import cyclotomic_poly
/// >>> cyclotomic_poly(6), cyclotomic_poly(12, "t")
/// (x**2 - x + 1, t**4 - t**2 + 1)
#[pyfunction]
#[pyo3(signature = (n, x="x", **limits))]
pub fn cyclotomic_poly<'py>(
    n: &Bound<'py, PyAny>,
    x: &str,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, limits) = (n.py(), read_limits(limits)?);
    check_name(x)?;
    let order = whole_argument(n)?;
    let too_large =
        || Failure(Error::invalid(format!("the cyclotomic polynomial {n} is too large")));
    let order = order.to_u64().ok_or_else(too_large)?;
    let value = run(py, limits, |limits| sorrel_factor::cyclotomic(order, limits))?;
    wrap(py, Listed::keep(Element { ring: Arc::new(PolyRing::new(ZZ, x)), value }))
}
