//! The class for rings, and the functions that make them.

use crate::convert::{Convert, Kind, Numbers, convert, from_sparse, is_same, order_name};
use crate::element::{Answer, PyElement, whole_argument, with_value, wrap};
use crate::errors::{Failure, Unsupported};
use crate::gpu::PyGpu;
use crate::integer::read_text;
use crate::numbers::{read_integer, write_integer};
use crate::operators::{Operation, operate};
use crate::rings::{AnyRing, Element, Listed, Value, Variables, each, each_poly, each_several};
use crate::several::{from_terms, read_terms};
use crate::work::run;
use pyo3::exceptions::{PyAttributeError, PyTypeError};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList, PyString, PyTuple};
use sorrel_base::{Error, Limits, Result};
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_int::Integer;
use sorrel_mpoly::Order;
use sorrel_opencl::OnGpu;
use sorrel_poly::{Coefficients, PolyRing};
use sorrel_ring::{
    Field, LongPrimeField, LongResiduesModN, PrimeField, QQ, ResiduesModN, Ring, ZZ,
};
use std::sync::Arc;

/// A ring, such as ZZ, GF(7), QQ["x"] or QQ["x", "y"]. Calling it makes an element.
///
/// >>> from sorrel import GF, QQ, ZZ
/// >>> QQ(1, 2), GF(7)(QQ(1, 2)), ZZ("123")
/// (QQ(1, 2), GF(7)(4), 123)
/// >>> QQ["x"]([1, 2, 3]), QQ["x"]({100: 1, 0: 2})
/// (3*x**2 + 2*x + 1, x**100 + 2)
/// >>> QQ["x", "y"]({(2, 0): 1, (0, 1): 3})
/// x**2 + 3*y
#[pyclass(name = "Ring", module = "sorrel", frozen)]
pub struct PyRing(pub AnyRing);

/// An element of this ring, from a value or a number of Python.
pub fn element<R: Convert>(ring: &R, object: &Bound<'_, PyAny>) -> PyResult<R::Element> {
    if let Some(n) = read_integer(object)? {
        return Ok(ring.integer(&n));
    }
    let value = with_value(object, |value| Ok(ring.take(value).map_err(Failure)?))?;
    value.ok_or_else(|| PyTypeError::new_err(format!("{object} is not a number")))
}

/// Elements of this ring from a list, or from anything else that Python can go through.
pub fn elements<R: Convert>(ring: &R, list: &Bound<'_, PyAny>) -> PyResult<Vec<R::Element>> {
    match list.cast::<PyList>() {
        Ok(list) => list.iter().map(|object| element(ring, &object)).collect(),
        Err(_) => list.try_iter()?.map(|object| element(ring, &object?)).collect(),
    }
}

/// An element from its coefficients, the lowest first, or from its terms: from a dict, or if there are
/// several variables.
fn from_list(ring: &AnyRing, list: &Bound<'_, PyAny>) -> PyResult<Value> {
    let extension = match ring {
        AnyRing::SmallField(ring) => {
            let f = elements(ring.ring().base(), list)?;
            let value = ring.element(&f).map_err(Failure)?;
            Some(Listed::keep(Element { ring: Arc::clone(ring), value }))
        }
        AnyRing::ExtensionField(ring) => Some(from_coefficients(ring, list)?),
        AnyRing::LongExtensionField(ring) => Some(from_coefficients(ring, list)?),
        _ => None,
    };
    if let Some(value) = extension {
        return Ok(value);
    }
    each_poly!(AnyRing, ring, ring => {
        let value = if list.is_instance_of::<PyDict>() {
            let terms = read_terms(ring.base(), 1, list)?.into_iter().map(|(e, c)| (e[0], c));
            from_sparse(ring, terms.collect()).map_err(Failure)?
        } else {
            ring.trim(elements(ring.base(), list)?)
        };
        Ok(Listed::keep(Element { ring: Arc::clone(ring), value }))
    }, each_several!(AnyRing, ring, ring => {
        let value = from_terms(&**ring, list)?;
        Ok(Listed::keep(Element { ring: Arc::clone(ring), value }))
    }, {
        let name = each!(AnyRing, ring, ring => ring.code());
        Err(PyTypeError::new_err(format!("an element of {name} is one number, not a list")))
    }))
}

fn from_coefficients<F>(ring: &Arc<ExtensionField<F>>, list: &Bound<'_, PyAny>) -> PyResult<Value>
where
    F: Field + Coefficients + Convert,
    ExtensionField<F>: Listed<Element = Vec<F::Element>>,
{
    let value = ring.element(&elements(ring.ring().base(), list)?);
    Ok(Listed::keep(Element { ring: Arc::clone(ring), value }))
}

/// An element of a ring from anything that can stand for one.
pub fn read_element(ring: &AnyRing, object: &Bound<'_, PyAny>) -> PyResult<Value> {
    let py = object.py();
    if let Ok(text) = object.cast::<PyString>() {
        let text = text.to_str()?;
        let value = match text.split_once('/') {
            None => read_text(py, text)?,
            Some((above, below)) => {
                operate(py, Operation::Divide, &read_text(py, above)?, &read_text(py, below)?)?
            }
        };
        return Ok(convert(&value, ring).map_err(Failure)?);
    }
    let is_list = object.cast::<PyElement>().is_err() && object.hasattr("__iter__")?;
    if is_list {
        return from_list(ring, object);
    }
    each!(AnyRing, ring, ring => {
        Ok(Listed::keep(Element { ring: Arc::clone(ring), value: element(&**ring, object)? }))
    })
}

#[pymethods]
impl PyRing {
    /// An element of this ring. With a second argument it is the quotient of both.
    ///
    /// >>> from sorrel import QQ, ZZ
    /// >>> QQ(6, 4), ZZ(QQ(4, 2))
    /// (QQ(3, 2), 2)
    #[pyo3(signature = (value, divisor=None, /))]
    fn __call__<'py>(
        &self,
        value: &Bound<'py, PyAny>,
        divisor: Option<&Bound<'py, PyAny>>,
    ) -> Answer<'py> {
        let py = value.py();
        let value = read_element(&self.0, value)?;
        let Some(divisor) = divisor else { return wrap(py, value) };
        let quotient = operate(py, Operation::Divide, &value, &read_element(&self.0, divisor)?)?;
        wrap(py, convert(&quotient, &self.0).map_err(Failure)?)
    }

    /// The polynomials over this ring in a variable with this name, or in several ones.
    ///
    /// >>> from sorrel import ZZ
    /// >>> x = ZZ["x"].gen()
    /// >>> (x + 1) ** 3
    /// x**3 + 3*x**2 + 3*x + 1
    /// >>> x, y = ZZ["x", "y"].gens()
    /// >>> (x + y) ** 2
    /// x**2 + 2*x*y + y**2
    fn __getitem__(&self, variables: &Bound<'_, PyAny>) -> PyResult<PyRing> {
        if let Ok(names) = variables.cast::<PyTuple>() {
            return self.poly_ring(names, "lex");
        }
        self.over(&Variables::One(read_name(variables)?))
    }

    /// The polynomials over this ring in several variables, with another order of the terms than "lex".
    ///
    /// The order "lex" compares the exponents of the first variable, then those of the second one, and so
    /// on. "grlex" compares the total degrees before that. "grevlex" compares the total degrees, and then
    /// the exponents from the last variable on, where the lower one wins.
    ///
    /// >>> from sorrel import QQ
    /// >>> x, y, z = QQ.poly_ring("x", "y", "z", order="grevlex").gens()
    /// >>> x + y**2 + x * z
    /// y**2 + x*z + x
    #[pyo3(signature = (*names, order="lex"))]
    fn poly_ring(&self, names: &Bound<'_, PyTuple>, order: &str) -> PyResult<PyRing> {
        let known = [Order::Lex, Order::Grlex, Order::Grevlex];
        let Some(order) = known.into_iter().find(|known| order_name(*known) == order) else {
            let why = format!("the order {order:?} is none of lex, grlex and grevlex");
            return Err(Failure(Error::invalid(why)).into());
        };
        let names = names.iter().map(|name| read_name(&name)).collect::<PyResult<Vec<_>>>()?;
        if names.is_empty() {
            return Err(Failure(Error::invalid("a ring of polynomials needs a variable")).into());
        }
        self.over(&Variables::Several(names, order))
    }

    /// The variable of a ring of polynomials, or of a field with p**k elements.
    ///
    /// >>> from sorrel import GF, QQ
    /// >>> QQ["x"].gen(), GF(3, 2).gen()
    /// (x, GF(3, 2)([0, 1]))
    #[pyo3(name = "gen")]
    fn generator<'py>(&self, py: Python<'py>) -> Answer<'py> {
        let mut values = self.values();
        match values.len() {
            1 => wrap(py, values.swap_remove(0)),
            0 => Err(PyTypeError::new_err(format!("{} has no variable", self.__repr__()))),
            _ => {
                let why =
                    format!("{} has several variables. Write gens() for all", self.__repr__());
                Err(PyTypeError::new_err(why))
            }
        }
    }

    /// All variables.
    ///
    /// >>> from sorrel import QQ
    /// >>> QQ["x", "y"].gens()
    /// (x, y)
    fn gens<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        let values = self.values().into_iter().map(|value| wrap(py, value));
        PyTuple::new(py, values.collect::<PyResult<Vec<_>>>()?)
    }

    /// The smallest n above 0 for which n * 1 is 0, or 0 if there is none.
    ///
    /// >>> from sorrel import GF, QQ
    /// >>> GF(3, 2).characteristic(), QQ.characteristic()
    /// (3, 0)
    fn characteristic<'py>(&self, py: Python<'py>) -> Answer<'py> {
        write_integer(py, &each!(AnyRing, &self.0, ring => ring.characteristic()))
    }

    /// The same field, with a GPU for products of large matrices. It is for GF(p) with p below 2**30.
    ///
    /// Determinants, inverses and solutions of equations are found with such products, so they get
    /// faster too. Matrices over GF(p) join in by themselves.
    ///
    /// >>> from sorrel import GF, Gpu, Unsupported
    /// >>> try:
    /// ...     field = GF(7).on(Gpu())
    /// ... except Unsupported:
    /// ...     field = GF(7)
    /// >>> field(3) + GF(7)(5) == 1
    /// True
    fn on(&self, gpu: &Bound<'_, PyGpu>) -> PyResult<PyRing> {
        let field = match &self.0 {
            AnyRing::PrimeField(field) => **field,
            AnyRing::OnGpu(field) => *field.field(),
            _ => {
                let what = format!("matrices over {} on a GPU", self.__repr__());
                return Err(Failure(Error::unsupported(what)).into());
            }
        };
        let field = OnGpu::new(field, Arc::clone(&gpu.get().0)).map_err(Failure)?;
        Ok(PyRing(Listed::any(Arc::new(field))))
    }

    /// How many elements there are, or None if they have no end.
    ///
    /// >>> from sorrel import GF, QQ
    /// >>> GF(3, 2).order(), QQ.order()
    /// (9, None)
    fn order<'py>(&self, py: Python<'py>) -> PyResult<Option<Bound<'py, PyAny>>> {
        let size = each!(AnyRing, &self.0, ring => ring.size());
        if size.is_zero() { Ok(None) } else { write_integer(py, &size).map(Some) }
    }

    /// Whether everything except 0 has an inverse.
    ///
    /// >>> from sorrel import GF, Zmod
    /// >>> GF(7).is_field, Zmod(7).is_field
    /// (True, False)
    #[getter]
    fn is_field(&self) -> bool {
        let (_, kind, variables) = each!(AnyRing, &self.0, ring => ring.parts());
        let has_inverses =
            matches!(kind, Kind::Rationals | Kind::Prime(_) | Kind::OnGpu(_) | Kind::Extension(_));
        has_inverses && variables == Variables::None
    }

    /// The ring of the coefficients, for polynomials.
    ///
    /// >>> from sorrel import QQ
    /// >>> QQ["x"].base
    /// QQ
    #[getter]
    fn base(&self) -> PyResult<PyRing> {
        let (base, _, variables) = each!(AnyRing, &self.0, ring => ring.parts());
        if variables == Variables::None { Err(self.no_polynomials()) } else { Ok(PyRing(base)) }
    }

    /// The name of the variable, for polynomials in one variable.
    ///
    /// >>> from sorrel import QQ
    /// >>> QQ["x"].variable
    /// 'x'
    #[getter]
    fn variable(&self) -> PyResult<String> {
        match each!(AnyRing, &self.0, ring => ring.parts()).2 {
            Variables::One(name) => Ok(name),
            Variables::None => Err(self.no_polynomials()),
            Variables::Several(..) => {
                let why = format!("{} may have several variables", self.__repr__());
                Err(PyAttributeError::new_err(why))
            }
        }
    }

    /// The names of all variables, for polynomials.
    ///
    /// >>> from sorrel import QQ
    /// >>> QQ["x", "y"].variables
    /// ('x', 'y')
    #[getter]
    fn variables<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        match each!(AnyRing, &self.0, ring => ring.parts()).2 {
            Variables::None => Err(self.no_polynomials()),
            Variables::One(name) => PyTuple::new(py, [name]),
            Variables::Several(names, _) => PyTuple::new(py, names),
        }
    }

    /// The name of the order that the terms have, for polynomials in several variables.
    ///
    /// >>> from sorrel import QQ
    /// >>> QQ["x", "y"].monomial_order
    /// 'lex'
    #[getter]
    fn monomial_order(&self) -> PyResult<&'static str> {
        match each!(AnyRing, &self.0, ring => ring.parts()).2 {
            Variables::Several(_, order) => Ok(order_name(order)),
            _ => {
                let why = format!("{} has no several variables", self.__repr__());
                Err(PyAttributeError::new_err(why))
            }
        }
    }

    /// The polynomial that is 0 in a field with p**k elements.
    ///
    /// >>> from sorrel import GF
    /// >>> GF(3, 2).modulus
    /// a**2 + a + 2
    #[getter]
    fn modulus<'py>(&self, py: Python<'py>) -> Answer<'py> {
        fn of<F: Listed>(ring: &PolyRing<F>, modulus: &[F::Element]) -> Value
        where
            PolyRing<F>: Listed<Element = Vec<F::Element>>,
        {
            Listed::keep(Element { ring: Arc::new(ring.clone()), value: modulus.to_vec() })
        }
        let modulus = match &self.0 {
            AnyRing::SmallField(field) => of(field.ring(), field.modulus()),
            AnyRing::ExtensionField(field) => of(field.ring(), field.modulus()),
            AnyRing::LongExtensionField(field) => of(field.ring(), field.modulus()),
            _ => {
                let why = format!("{} is not a field with p**k elements", self.__repr__());
                return Err(PyAttributeError::new_err(why));
            }
        };
        wrap(py, modulus)
    }

    fn __eq__(&self, other: &Bound<'_, PyAny>) -> bool {
        other.cast::<PyRing>().is_ok_and(|other| is_same(&self.0, &other.get().0))
    }
    fn __hash__(&self, py: Python<'_>) -> PyResult<isize> {
        self.__repr__().into_pyobject(py)?.hash()
    }
    fn __repr__(&self) -> String {
        each!(AnyRing, &self.0, ring => ring.code())
    }
}

impl PyRing {
    /// The polynomials in these variables over this ring.
    fn over(&self, variables: &Variables) -> PyResult<PyRing> {
        let (base, _, own) = each!(AnyRing, &self.0, ring => ring.parts());
        if own != Variables::None {
            let name = each!(AnyRing, &base, base => base.code());
            let way = own.and(variables).code(&name);
            let what = format!("polynomials over {}. Write {way} instead", self.__repr__());
            return Err(Failure(Error::unsupported(what)).into());
        }
        let ring = each!(AnyRing, &self.0, ring => ring.polynomials(variables));
        Ok(PyRing(ring.map_err(Failure)?))
    }

    /// All variables as elements.
    fn values(&self) -> Vec<Value> {
        each!(AnyRing, &self.0, ring => {
            let keep = |value| Listed::keep(Element { ring: Arc::clone(ring), value });
            ring.generators().into_iter().map(keep).collect()
        })
    }

    fn no_polynomials(&self) -> PyErr {
        PyAttributeError::new_err(format!("{} is not a ring of polynomials", self.__repr__()))
    }
}

/// The name of a variable.
fn read_name(name: &Bound<'_, PyAny>) -> PyResult<String> {
    let name = name
        .cast::<PyString>()
        .map_err(|_| PyTypeError::new_err("a variable is given by its name, as in QQ[\"x\"]"))?;
    check_name(name.to_str()?)?;
    Ok(name.to_str()?.to_owned())
}

/// A variable has to be a name that Python can read, or what gets printed could not be pasted back.
pub fn check_name(name: &str) -> PyResult<()> {
    let starts_well = name.starts_with(|c: char| c.is_alphabetic() || c == '_');
    if starts_well && name.chars().all(|c| c.is_alphanumeric() || c == '_') {
        return Ok(());
    }
    Err(Failure(Error::invalid(format!("{name:?} can't be the name of a variable"))).into())
}

/// The integers modulo n.
///
/// >>> from sorrel import Zmod
/// >>> Zmod(10)(7) * 8
/// Zmod(10)(6)
#[pyfunction]
#[pyo3(name = "Zmod")]
pub fn integers_modulo(n: &Bound<'_, PyAny>) -> PyResult<PyRing> {
    let n = whole_argument(n)?;
    Ok(PyRing(match n.to_u64() {
        Some(word) => Listed::any(Arc::new(ResiduesModN::new(word).map_err(Failure)?)),
        None => Listed::any(Arc::new(LongResiduesModN::new(n).map_err(Failure)?)),
    }))
}

/// p and k with p**k = q, where p is not a power itself.
fn split_power(q: &Integer, limits: &Limits) -> Result<(Integer, usize)> {
    let (mut p, mut k) = (q.clone(), 1);
    let mut degree = 2;
    while degree < p.bits() {
        limits.check()?;
        let (root, is_exact) = p.root(degree as u64, limits)?;
        if is_exact {
            (p, k) = (root, k * degree);
        } else {
            degree += 1;
        }
    }
    Ok((p, k))
}

/// The finite field with `order` elements, or with `order ** degree` elements for a prime `order`.
///
/// The elements of a field with p**k elements are polynomials in the variable `name`, modulo a polynomial
/// of degree k that Sorrel finds, or that is given as `modulus`. A number above 2**64 is proven prime as
/// far as the factors of p - 1 reach, and `check=False` takes your word for it instead.
///
/// >>> from sorrel import GF
/// >>> a = GF(9).gen()
/// >>> a ** 2, a ** 8
/// (GF(3, 2)([1, 2]), GF(3, 2)(1))
/// >>> GF(2**127 - 1, check=False).order() == 2**127 - 1
/// True
#[pyfunction]
#[pyo3(name = "GF", signature = (order, degree=None, *, name="a", modulus=None, check=true))]
pub fn finite_field(
    order: &Bound<'_, PyAny>,
    degree: Option<usize>,
    name: &str,
    modulus: Option<&Bound<'_, PyAny>>,
    check: bool,
) -> PyResult<PyRing> {
    let py = order.py();
    check_name(name)?;
    let mut parts = (whole_argument(order)?, degree.unwrap_or(1));
    if degree.is_none() && check {
        parts = run(py, Limits::none(), |limits| split_power(&parts.0, limits))?;
    }
    let (p, degree) = parts;
    if let Some(p) = p.to_u64() {
        let base = PrimeField::new(p).map_err(Failure)?;
        return match degree {
            1 => Ok(PyRing(Listed::any(Arc::new(base)))),
            _ => small_or_large(py, base, p, degree, name, modulus),
        };
    }
    if check {
        prove_prime(py, &p)?;
    }
    let base = LongPrimeField::trusting(p).map_err(Failure)?;
    match degree {
        1 => Ok(PyRing(Listed::any(Arc::new(base)))),
        _ => Ok(PyRing(Listed::any(Arc::new(extension(py, base, degree, name, modulus)?)))),
    }
}

/// A long number is proven prime before it can be the order of a field, or the call is refused.
fn prove_prime(py: Python<'_>, p: &Integer) -> PyResult<()> {
    let found = run(py, Limits::none(), |limits| sorrel_prime::is_prime(p, limits));
    match found {
        Ok(true) => Ok(()),
        Ok(false) => Err(Failure(Error::invalid(format!("{p} is not a prime"))).into()),
        Err(error) if error.is_instance_of::<Unsupported>(py) => {
            let what =
                format!("proving that {p} is a prime. GF({p}, check=False) takes your word for it");
            Err(Failure(Error::unsupported(what)).into())
        }
        Err(error) => Err(error),
    }
}

/// A field with up to 2^16 elements computes with tables.
fn small_or_large(
    py: Python<'_>,
    base: PrimeField,
    p: u64,
    degree: usize,
    name: &str,
    modulus: Option<&Bound<'_, PyAny>>,
) -> PyResult<PyRing> {
    let size = u32::try_from(degree).ok().and_then(|degree| p.checked_pow(degree));
    if degree == 0 || size.is_none_or(|size| size > 1 << 16) {
        return Ok(PyRing(Listed::any(Arc::new(extension(py, base, degree, name, modulus)?))));
    }
    let field = match modulus {
        None => run(py, Limits::none(), |limits| SmallField::new(p, degree, name, limits))?,
        Some(modulus) => {
            let modulus = coefficients(&base, modulus, degree)?;
            let ring = PolyRing::new(base, name);
            run(py, Limits::none(), |limits| SmallField::with_modulus(ring, &modulus, limits))?
        }
    };
    Ok(PyRing(Listed::any(Arc::new(field))))
}

fn extension<F: Field + Coefficients + Numbers + Convert>(
    py: Python<'_>,
    base: F,
    degree: usize,
    name: &str,
    modulus: Option<&Bound<'_, PyAny>>,
) -> PyResult<ExtensionField<F>> {
    let Some(modulus) = modulus else {
        return run(py, Limits::none(), |limits| ExtensionField::new(base, degree, name, limits));
    };
    let modulus = coefficients(&base, modulus, degree)?;
    let ring = PolyRing::new(base, name);
    run(py, Limits::none(), |limits| ExtensionField::with_modulus(ring, &modulus, limits))
}

/// The coefficients of a modulus, which is a list or a polynomial in any variable.
fn coefficients<F: Numbers + Convert>(
    base: &F,
    modulus: &Bound<'_, PyAny>,
    degree: usize,
) -> PyResult<Vec<F::Element>> {
    let list = match modulus.cast::<PyElement>() {
        Err(_) => elements(base, modulus)?,
        Ok(f) => {
            let numbers = each!(Value, &f.get().0, f => f.ring.numbers(&f.value));
            let list = numbers.and_then(|list| list.iter().map(|c| base.accept(c)).collect());
            list.map_err(Failure)?
        }
    };
    let last = list.iter().rposition(|c| !base.is_zero(c));
    if last != Some(degree) {
        let why = format!("this modulus doesn't have the degree {degree}");
        return Err(Failure(Error::invalid(why)).into());
    }
    Ok(list)
}

/// The rings that need no arguments.
pub fn add_constants(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add("ZZ", PyRing(Listed::any(Arc::new(ZZ))))?;
    module.add("QQ", PyRing(Listed::any(Arc::new(QQ))))
}
