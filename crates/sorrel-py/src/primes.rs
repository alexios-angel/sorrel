//! Primes and the factors of integers, with the names that SymPy gives them.

use crate::congruences::{write_integers, write_rational};
use crate::element::{Answer, whole_argument};
use crate::errors::Failure;
use crate::expression::PyExpr;
use crate::fractions::whole_part;
use crate::numbers::write_integer;
use crate::work::{read_limits, run};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyDict, PyList, PyTuple};
use sorrel_base::{Error, Limits, Result};
use sorrel_expr::Kind;
use sorrel_int::{Fraction, Integer};
use sorrel_prime::{Primality, Primes};

/// An answer that is right only as long as a number that no test could prove prime really is one.
///
/// `value` is the answer itself, and `assumes` says what it rests on. `bool()` of it raises a
/// `TypeError`, so that it cannot be taken for the answer.
///
/// >>> from sorrel import Unproven
/// >>> answer = Unproven(True, "that 5 is prime")
/// >>> answer.value, answer.assumes
/// (True, 'that 5 is prime')
/// >>> bool(answer)
/// Traceback (most recent call last):
/// TypeError: an unproven answer is not True or False; read .value
#[pyclass(name = "Unproven", module = "sorrel", frozen)]
pub struct Unproven {
    /// The answer, as far as the tests go.
    #[pyo3(get)]
    value: Py<PyAny>,
    /// What has to be true for the answer to be right.
    #[pyo3(get)]
    assumes: String,
}

#[pymethods]
impl Unproven {
    #[new]
    #[pyo3(signature = (value, assumes))]
    fn new(value: Py<PyAny>, assumes: String) -> Unproven {
        Unproven { value, assumes }
    }

    fn __bool__(&self) -> PyResult<bool> {
        Err(PyTypeError::new_err("an unproven answer is not True or False; read .value"))
    }

    fn __repr__(&self, py: Python<'_>) -> PyResult<String> {
        let value = self.value.bind(py).repr()?;
        Ok(format!("Unproven(value={value}, assumes={:?})", self.assumes))
    }
}

/// An answer together with what it assumes.
fn unproven<'py>(value: Bound<'py, PyAny>, assumes: String) -> Answer<'py> {
    let py = value.py();
    Ok(Bound::new(py, Unproven { value: value.unbind(), assumes })?.into_any())
}

/// `True` or `False` as Python's own objects.
fn truth(py: Python<'_>, value: bool) -> Answer<'_> {
    Ok(PyBool::new(py, value).to_owned().into_any())
}

/// What a number that is only probably prime leaves open.
fn assumption(n: &Integer) -> String {
    format!("that {n} is prime")
}

/// Whether `n` is a prime.
///
/// Words are proven, and so is every number up to 3317044064679887385961981. Above that the factors
/// of n - 1 prove it as far as they are within reach, and a number that only passes the test of
/// Baillie, Pomerance, Selfridge and Wagstaff is refused by name. `proof=False` asks for the answer
/// of that test instead, which comes as an `Unproven` answer.
///
/// >>> from sorrel import isprime
/// >>> isprime(13), isprime(15)
/// (True, False)
/// >>> isprime(2 ** 89 - 1)
/// True
/// >>> isprime(2 ** 521 - 1, proof=False).value
/// True
#[pyfunction]
#[pyo3(signature = (n, *, proof=true, **limits))]
pub fn isprime<'py>(
    n: &Bound<'py, PyAny>,
    proof: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, n) = (n.py(), integer_argument(n)?);
    if proof {
        let how = run(py, read_limits(limits)?, |limits| sorrel_prime::is_prime(&n, limits))?;
        return truth(py, how);
    }
    let found = run(py, read_limits(limits)?, |limits| sorrel_prime::primality(&n, limits))?;
    match found {
        Primality::ProbablePrime => unproven(truth(py, true)?, assumption(&n)),
        other => truth(py, other == Primality::Prime),
    }
}

/// A prime as a number, or as an `Unproven` answer when only a test says that it is one.
fn perhaps_prime<'py>(py: Python<'py>, found: &Integer, proof: bool) -> Answer<'py> {
    let value = write_integer(py, found)?;
    if proof {
        return Ok(value);
    }
    let how = run(py, Limits::none(), |limits| sorrel_prime::primality(found, limits))?;
    match how {
        Primality::ProbablePrime => unproven(value, assumption(found)),
        _ => Ok(value),
    }
}

/// The smallest prime above `n`, or the `ith` one above it.
///
/// Above 2^64 the prime is proven, or refused by name; `proof=False` gives an `Unproven` answer
/// instead.
///
/// >>> from sorrel import nextprime
/// >>> [(i, nextprime(i)) for i in range(10, 15)]
/// [(10, 11), (11, 13), (12, 13), (13, 17), (14, 17)]
/// >>> nextprime(2, ith=2)
/// 5
#[pyfunction]
#[pyo3(signature = (n, ith=1, *, proof=true, **limits))]
pub fn nextprime<'py>(
    n: &Bound<'py, PyAny>,
    ith: i64,
    proof: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, n) = (n.py(), integer_argument(n)?);
    if ith < 1 {
        return Err(PyValueError::new_err("ith should be an integer >= 1"));
    }
    let steps = |limits: &Limits| {
        let mut found = n.clone();
        for _ in 0..ith {
            found = match proof {
                true => sorrel_prime::next_prime(&found, limits)?,
                false => sorrel_prime::next_probable_prime(&found, limits)?,
            };
        }
        Ok(found)
    };
    let found = run(py, read_limits(limits)?, steps)?;
    perhaps_prime(py, &found, proof)
}

/// The largest prime below `n`.
///
/// >>> from sorrel import prevprime
/// >>> [(i, prevprime(i)) for i in range(10, 15)]
/// [(10, 7), (11, 7), (12, 11), (13, 11), (14, 13)]
#[pyfunction]
#[pyo3(signature = (n, *, proof=true, **limits))]
pub fn prevprime<'py>(
    n: &Bound<'py, PyAny>,
    proof: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, n) = (n.py(), integer_argument(n)?);
    let step = |limits: &Limits| match proof {
        true => sorrel_prime::previous_prime(&n, limits),
        false => sorrel_prime::previous_probable_prime(&n, limits),
    };
    match run(py, read_limits(limits)?, step)? {
        Some(found) => perhaps_prime(py, &found, proof),
        None => Err(PyValueError::new_err(format!("no primes below {n}"))),
    }
}

/// The `nth` prime, counted from 2 as the first one.
///
/// >>> from sorrel import prime
/// >>> prime(10), prime(1)
/// (29, 2)
#[pyfunction]
#[pyo3(signature = (nth, **limits))]
pub fn prime<'py>(nth: &Bound<'py, PyAny>, limits: Option<&Bound<'py, PyDict>>) -> PyResult<u64> {
    let (py, nth) = (nth.py(), integer_argument(nth)?);
    let Some(count) = nth.to_u64().filter(|&count| count > 0) else {
        return Err(PyValueError::new_err(format!("nth must be a positive integer, not {nth}")));
    };
    run(py, read_limits(limits)?, |limits| sorrel_prime::nth_prime(count, limits))
}

/// How many primes there are up to `n`, which need not be whole.
///
/// >>> from sorrel import primepi
/// >>> primepi(25)
/// 9
#[pyfunction]
#[pyo3(signature = (n, **limits))]
pub fn primepi<'py>(n: &Bound<'py, PyAny>, limits: Option<&Bound<'py, PyDict>>) -> PyResult<u64> {
    let (py, limits) = (n.py(), read_limits(limits)?);
    let n = whole_part(n, &limits)?;
    if n.is_negative() {
        return Ok(0);
    }
    let Some(bound) = n.to_u64() else {
        let what = format!("how many primes there are up to {n}");
        return Err(Failure(Error::unsupported(what)).into());
    };
    run(py, limits, |limits| sorrel_prime::prime_count(bound, limits))
}

/// The primes from `a` up to `b`, without `b` itself. Without `b` they start at 2 and end below `a`.
///
/// >>> from sorrel import primerange
/// >>> list(primerange(19))
/// [2, 3, 5, 7, 11, 13, 17]
/// >>> list(primerange(7, 19))
/// [7, 11, 13, 17]
#[pyfunction]
#[pyo3(signature = (a, b=None, **limits))]
pub fn primerange<'py>(
    a: &Bound<'py, PyAny>,
    b: Option<&Bound<'py, PyAny>>,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<Bound<'py, PyList>> {
    let py = a.py();
    let (low, high) = match b {
        None => (Integer::from(2), integer_argument(a)?),
        Some(b) => (integer_argument(a)?, integer_argument(b)?),
    };
    let high = word_bound(&high, "the primes")?;
    // A lower bound that no word holds is above the upper one, which does hold, so nothing is left.
    let low = low.to_u64().unwrap_or(if low.is_negative() { 0 } else { high });
    let found = run(py, read_limits(limits)?, |limits| {
        Primes::new(low, high, limits).collect::<Result<Vec<u64>>>()
    })?;
    PyList::new(py, found)
}

/// A bound that has to fit into a word, because the sieve counts in words.
fn word_bound(n: &Integer, what: &str) -> PyResult<u64> {
    match n.to_u64() {
        Some(bound) => Ok(bound),
        None if n.is_negative() => Ok(0),
        None => Err(Failure(Error::unsupported(format!("{what} up to {n}"))).into()),
    }
}

/// A prime that is at least `a` and below `b`, picked at random.
///
/// >>> from sorrel import isprime, randprime
/// >>> isprime(randprime(1, 30))
/// True
#[pyfunction]
#[pyo3(signature = (a, b, **limits))]
pub fn randprime<'py>(
    a: &Bound<'py, PyAny>,
    b: &Bound<'py, PyAny>,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, a, b) = (a.py(), integer_argument(a)?, integer_argument(b)?);
    if a >= b {
        return Ok(py.None().into_bound(py));
    }
    let bounds = (write_integer(py, &(&a - 1))?, write_integer(py, &b)?);
    let random = py.import("random")?.call_method1("randint", bounds)?;
    let from = integer_argument(&random)?;
    let limits = read_limits(limits)?;
    // The prime after a random number of the range, or else the last prime of the range.
    let found = run(py, limits.clone(), |limits| sorrel_prime::next_prime(&from, limits))?;
    if found < b {
        return write_integer(py, &found);
    }
    let below = run(py, limits, |limits| sorrel_prime::previous_prime(&b, limits))?;
    match below.filter(|p| p >= &a) {
        Some(p) => write_integer(py, &p),
        None => Err(PyValueError::new_err("no primes exist in the specified range")),
    }
}

/// The product of the first `n` primes, or of the primes up to `n` with `nth=False`. Then `n` need
/// not be whole.
///
/// >>> from sorrel import primorial, sqrt
/// >>> primorial(4), primorial(4, nth=False), primorial(sqrt(101), nth=False)
/// (210, 6, 210)
#[pyfunction]
#[pyo3(signature = (n, nth=true, **limits))]
pub fn primorial<'py>(
    n: &Bound<'py, PyAny>,
    nth: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, limits) = (n.py(), read_limits(limits)?);
    let n = if nth { integer_argument(n)? } else { whole_part(n, &limits)? };
    let bound = word_bound(&n, "the product of the primes")?;
    let found = run(py, limits, |limits| sorrel_prime::primorial(bound, nth, limits))?;
    write_integer(py, &found)
}

/// The number that a factorization stands for, where a `dict` means the product of its powers.
fn number_of(object: &Bound<'_, PyAny>) -> PyResult<Integer> {
    let Ok(pairs) = object.cast::<PyDict>() else {
        return integer_argument(object);
    };
    let mut product = Integer::ONE;
    for (base, exponent) in pairs {
        let (base, exponent) = (integer_argument(&base)?, integer_argument(&exponent)?);
        let Some(exponent) = exponent.to_u64() else {
            return Err(PyValueError::new_err(format!("{exponent} is no exponent of {base}")));
        };
        product *= base.power(exponent);
    }
    Ok(product)
}

/// The primes of `n` with their exponents, ascending.
///
/// Every prime is proven, or the call is refused by name. `proof=False` gives an `Unproven` answer
/// with the factors in it, where some of them only passed the test of Baillie, Pomerance, Selfridge
/// and Wagstaff. With a `limit` only the primes up to it are divided out, and the last factor can be
/// a composite number. `multiple=True` gives a list with every prime as often as it divides.
///
/// >>> from sorrel import factorint
/// >>> factorint(2000)
/// {2: 4, 5: 3}
/// >>> factorint(65537), factorint(-16)
/// ({65537: 1}, {-1: 1, 2: 4})
/// >>> factorint(24, multiple=True)
/// [2, 2, 2, 3]
/// >>> factorint(10000000001, limit=200)
/// {101: 1, 99009901: 1}
#[pyfunction]
#[pyo3(signature = (n, limit=None, *, multiple=false, visual=None, proof=true, **limits))]
pub fn factorint<'py>(
    n: &Bound<'py, PyAny>,
    limit: Option<u64>,
    multiple: bool,
    visual: Option<bool>,
    proof: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, n) = (n.py(), number_of(n)?);
    if visual == Some(true) {
        let what = "factorint(visual=True), which writes the factors as a formula";
        return Err(Failure(Error::unsupported(what)).into());
    }
    if n.is_zero() || n.is_one() || n == Integer::from(-1) {
        let found = if n.is_one() { Vec::new() } else { vec![(n, 1)] };
        return written(py, &found, multiple);
    }
    let factors = factors_of(py, &n, limit, (proof, read_limits(limits)?))?;
    let answer = written(py, &factors, multiple)?;
    match proof {
        true => Ok(answer),
        false => perhaps_factors(py, &factors, answer),
    }
}

/// The factors of a number, with the sign of a negative one among them.
fn factors_of(
    py: Python<'_>,
    n: &Integer,
    limit: Option<u64>,
    (proof, limits): (bool, Limits),
) -> PyResult<Vec<(Integer, u64)>> {
    let work = |limits: &Limits| match (limit, proof) {
        (Some(limit), _) => sorrel_prime::factor_to_limit(n, limit, limits),
        (None, true) => sorrel_prime::factor(n, limits),
        (None, false) => Ok(sorrel_prime::factor_probable(n, limits)?
            .into_iter()
            .map(|(p, e, _)| (p, e))
            .collect()),
    };
    let mut factors = run(py, limits, work)?;
    if n.is_negative() {
        factors.insert(0, (Integer::from(-1), 1));
    }
    Ok(factors)
}

/// The factors as a `dict` of prime to exponent, or as a list with repeats.
fn written<'py>(py: Python<'py>, factors: &[(Integer, u64)], multiple: bool) -> Answer<'py> {
    if multiple {
        let mut all = Vec::new();
        for (prime, exponent) in factors {
            all.extend((0..*exponent).map(|_| write_integer(py, prime)));
        }
        return Ok(PyList::new(py, all.into_iter().collect::<PyResult<Vec<_>>>()?)?.into_any());
    }
    let found = PyDict::new(py);
    for (prime, exponent) in factors {
        found.set_item(write_integer(py, prime)?, *exponent)?;
    }
    Ok(found.into_any())
}

/// The factors, as an `Unproven` answer when one of them is only probably prime.
fn perhaps_factors<'py>(
    py: Python<'py>,
    factors: &[(Integer, u64)],
    answer: Bound<'py, PyAny>,
) -> Answer<'py> {
    let mut open = Vec::new();
    for (prime, _) in factors {
        let how = run(py, Limits::none(), |limits| sorrel_prime::primality(prime, limits))?;
        if how == Primality::ProbablePrime {
            open.push(prime.to_string());
        }
    }
    match open.is_empty() {
        true => Ok(answer),
        false => unproven(answer, format!("that {} is prime", open.join(" and "))),
    }
}

/// The different primes of `n`, ascending, without their exponents.
///
/// A last factor that a `limit` left composite is left out.
///
/// >>> from sorrel import primefactors
/// >>> primefactors(6), primefactors(-5), primefactors(123456)
/// ([2, 3], [5], [2, 3, 643])
/// >>> primefactors(10000000001, limit=300)
/// [101]
#[pyfunction]
#[pyo3(signature = (n, limit=None, **limits))]
pub fn primefactors<'py>(
    n: &Bound<'py, PyAny>,
    limit: Option<u64>,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<Bound<'py, PyList>> {
    let (py, n) = (n.py(), integer_argument(n)?);
    if n.is_zero() || n.abs().is_one() {
        return Ok(PyList::empty(py));
    }
    let factors = factors_of(py, &n, limit, (limit.is_none(), read_limits(limits)?))?;
    let mut found = Vec::new();
    for (place, (prime, _)) in factors.iter().enumerate() {
        // Only the last factor can be composite, and it is left out then.
        let is_last = place + 1 == factors.len();
        let how = run(py, Limits::none(), |limits| sorrel_prime::primality(prime, limits))?;
        if (!is_last || how != Primality::Composite) && !prime.abs().is_one() {
            found.push(write_integer(py, prime)?);
        }
    }
    PyList::new(py, found)
}

/// All the divisors of `n`, ascending, with 1 and `n` itself among them.
///
/// With `generator=True` they come from an iterator, in the order in which they are built.
///
/// >>> from sorrel import divisors
/// >>> divisors(24)
/// [1, 2, 3, 4, 6, 8, 12, 24]
/// >>> divisors(24, proper=True)
/// [1, 2, 3, 4, 6, 8, 12]
/// >>> list(divisors(24, generator=True))
/// [1, 2, 4, 8, 3, 6, 12, 24]
#[pyfunction]
#[pyo3(signature = (n, generator=false, proper=false, **limits))]
pub fn divisors<'py>(
    n: &Bound<'py, PyAny>,
    generator: bool,
    proper: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, n) = (n.py(), integer_argument(n)?);
    let mut found = run(py, read_limits(limits)?, |limits| match generator {
        true => sorrel_prime::unsorted_divisors(&n, limits),
        false => sorrel_prime::divisors(&n, limits),
    })?;
    // The number itself is the last one in both orders.
    if proper {
        found.pop();
    }
    let found = write_integers(py, &found)?;
    Ok(if generator { found.try_iter()?.into_any() } else { found.into_any() })
}

/// How many divisors `n` has, or how many of them a `modulus` divides.
///
/// >>> from sorrel import divisor_count
/// >>> divisor_count(6), divisor_count(6, 2), divisor_count(6, proper=True)
/// (4, 2, 3)
#[pyfunction]
#[pyo3(signature = (n, modulus=None, proper=false, **limits))]
pub fn divisor_count<'py>(
    n: &Bound<'py, PyAny>,
    modulus: Option<&Bound<'py, PyAny>>,
    proper: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, n) = (n.py(), integer_argument(n)?);
    let found = divided_by(&n, modulus)?.filter(|n| !n.is_zero());
    let Some(n) = found else {
        return write_integer(py, &Integer::ZERO);
    };
    let mut count =
        run(py, read_limits(limits)?, |limits| sorrel_prime::divisor_count(&n.abs(), limits))?;
    if proper && !count.is_zero() {
        count = &count - 1;
    }
    write_integer(py, &count)
}

/// The number whose divisors are counted: those of n that a modulus divides are those of n over it.
fn divided_by(n: &Integer, modulus: Option<&Bound<'_, PyAny>>) -> PyResult<Option<Integer>> {
    let Some(modulus) = modulus else {
        return Ok(Some(n.clone()));
    };
    let modulus = integer_argument(modulus)?;
    if modulus.is_zero() {
        return Ok(None);
    }
    let (whole, rest) = n.div_rem(&modulus).map_err(Failure)?;
    Ok(rest.is_zero().then_some(whole))
}

/// The sum of the `k`-th powers of the divisors of `n`.
///
/// >>> from sorrel import divisor_sigma
/// >>> divisor_sigma(18, 0), divisor_sigma(39), divisor_sigma(12, 2)
/// (6, 56, 210)
#[pyfunction]
#[pyo3(signature = (n, k=1, **limits))]
pub fn divisor_sigma<'py>(
    n: &Bound<'py, PyAny>,
    k: u64,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, n) = (n.py(), integer_argument(n)?);
    let sum = run(py, read_limits(limits)?, |limits| sorrel_prime::divisor_sigma(&n, k, limits))?;
    write_integer(py, &sum)
}

/// How many numbers up to `n` have no factor in common with it.
///
/// >>> from sorrel import totient
/// >>> totient(1), totient(25)
/// (1, 20)
#[pyfunction]
#[pyo3(signature = (n, **limits))]
pub fn totient<'py>(n: &Bound<'py, PyAny>, limits: Option<&Bound<'py, PyDict>>) -> Answer<'py> {
    let (py, n) = (n.py(), integer_argument(n)?);
    let found = run(py, read_limits(limits)?, |limits| sorrel_prime::totient(&n, limits))?;
    write_integer(py, &found)
}

/// The smallest exponent that takes every number coprime to `n` to 1 modulo `n` (Carmichael).
///
/// >>> from sorrel import reduced_totient
/// >>> reduced_totient(1), reduced_totient(8), reduced_totient(30)
/// (1, 2, 4)
#[pyfunction]
#[pyo3(signature = (n, **limits))]
pub fn reduced_totient<'py>(
    n: &Bound<'py, PyAny>,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, n) = (n.py(), integer_argument(n)?);
    let found = run(py, read_limits(limits)?, |limits| sorrel_prime::reduced_totient(&n, limits))?;
    write_integer(py, &found)
}

/// 1 for a number with an even number of primes, -1 for an odd one, and 0 when a square divides it.
///
/// >>> from sorrel import mobius
/// >>> mobius(13 * 7), mobius(13 * 7 * 5), mobius(13 ** 2)
/// (1, -1, 0)
#[pyfunction]
#[pyo3(signature = (n, **limits))]
pub fn mobius<'py>(n: &Bound<'py, PyAny>, limits: Option<&Bound<'py, PyDict>>) -> PyResult<i32> {
    let (py, n) = (n.py(), integer_argument(n)?);
    run(py, read_limits(limits)?, |limits| sorrel_prime::moebius(&n, limits))
}

/// The base and the exponent of a perfect power, or `False` when `n` is none.
///
/// The largest exponent is taken, or the smallest with `big=False`. With `candidates` only those
/// exponents are tried.
///
/// >>> from sorrel import perfect_power
/// >>> perfect_power(16), perfect_power(16, big=False), perfect_power(-8)
/// ((2, 4), (4, 2), (-2, 3))
/// >>> perfect_power(5), perfect_power(3 ** 8, [9])
/// (False, False)
///
/// A fraction is a power when both its parts are, with a common exponent, as in SymPy.
///
/// >>> from fractions import Fraction
/// >>> perfect_power(Fraction(-27, 8)), perfect_power(Fraction(4, 27))
/// ((QQ(-3, 2), 3), False)
#[pyfunction]
#[pyo3(signature = (n, candidates=None, big=true, factor=true, **limits))]
pub fn perfect_power<'py>(
    n: &Bound<'py, PyAny>,
    candidates: Option<Vec<u64>>,
    big: bool,
    factor: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let _ = factor;
    let (py, (above, below)) = (n.py(), fraction_parts(n)?);
    let degrees = candidates.as_deref();
    let found = run(py, read_limits(limits)?, |limits| match below.is_one() {
        true => {
            Ok(power_of_whole(&above, degrees, big, limits)?.map(|(b, e)| (b, Integer::ONE, e)))
        }
        false => power_of_fraction((&above, &below), degrees, big, limits),
    })?;
    match found {
        None => truth(py, false),
        Some((base, under, degree)) if under.is_one() => {
            Ok((write_integer(py, &base)?, degree).into_pyobject(py)?.into_any())
        }
        Some((base, under, degree)) => {
            let base = write_rational(py, Fraction::new(base, under).map_err(Failure)?)?;
            Ok((base, degree).into_pyobject(py)?.into_any())
        }
    }
}

/// The power of a whole number, among the exponents that are allowed, if they are given.
fn power_of_whole(
    n: &Integer,
    degrees: Option<&[u64]>,
    big: bool,
    limits: &Limits,
) -> Result<Option<(Integer, u64)>> {
    match degrees {
        Some(degrees) => among(n, degrees, big, limits),
        None => largest_or_smallest(n, big, limits),
    }
}

/// The power of a fraction in lowest terms: the parts of the base and the exponent. Its parts are
/// powers with the same exponent, so that exponent divides the largest exponents of both.
fn power_of_fraction(
    (above, below): (&Integer, &Integer),
    degrees: Option<&[u64]>,
    big: bool,
    limits: &Limits,
) -> Result<Option<(Integer, Integer, u64)>> {
    if above.is_one() {
        let found = power_of_whole(below, degrees, big, limits)?;
        return Ok(found.map(|(base, degree)| (Integer::ONE, base, degree)));
    }
    let parts =
        (sorrel_prime::perfect_power(above, limits)?, sorrel_prime::perfect_power(below, limits)?);
    let (Some((top, high)), Some((bottom, low))) = parts else { return Ok(None) };
    let common = gcd_of_words(high, low);
    let degree = match degrees {
        Some(degrees) => {
            let fits = degrees.iter().copied().filter(|&d| d > 1 && common.is_multiple_of(d));
            if big { fits.max() } else { fits.min() }
        }
        None if common == 1 => None,
        None if big => Some(common),
        None => sorrel_prime::factor_word(common)?.first().map(|&(p, _)| p),
    };
    Ok(degree.map(|d| (top.power(high / d), bottom.power(low / d), d)))
}

/// The greatest common divisor of two words, by Euclid's algorithm.
fn gcd_of_words(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd_of_words(b, a % b) }
}

/// The power with the largest or the smallest exponent among the degrees that are allowed.
fn among(
    n: &Integer,
    degrees: &[u64],
    big: bool,
    limits: &Limits,
) -> Result<Option<(Integer, u64)>> {
    // Zero, one and the primes two and three are no power with an exponent of its own, and a
    // negative number has no root of an even degree.
    if n.bits() < 3 {
        return Ok(None);
    }
    let allowed = |&degree: &u64| degree > 1 && !(n.is_negative() && degree.is_multiple_of(2));
    let mut found = None;
    for degree in degrees.iter().copied().filter(allowed) {
        limits.check()?;
        let (root, is_exact) = n.root(degree, limits)?;
        let is_better = found.as_ref().is_none_or(|(_, taken)| (degree > *taken) == big);
        if is_exact && is_better {
            found = Some((root, degree));
        }
    }
    Ok(found)
}

/// The power with the largest exponent, or the one with the smallest, which is a prime.
fn largest_or_smallest(n: &Integer, big: bool, limits: &Limits) -> Result<Option<(Integer, u64)>> {
    let Some((base, degree)) = sorrel_prime::perfect_power(n, limits)? else {
        return Ok(None);
    };
    if big {
        return Ok(Some((base, degree)));
    }
    // Every divisor of the largest exponent is an exponent as well, so its smallest prime is the
    // smallest one, and the base grows by the rest of the exponent.
    let least = sorrel_prime::factor_word(degree)?.first().map_or(degree, |&(p, _)| p);
    Ok(Some((base.power(degree / least), least)))
}

/// How often `p` divides `n`. In a fraction the number below the line counts negative, and an
/// unevaluated factorial is not computed.
///
/// >>> from sorrel import factorial, multiplicity
/// >>> [multiplicity(5, n) for n in [8, 5, 25, 125, 250]]
/// [0, 1, 2, 3, 3]
/// >>> multiplicity(10, factorial(10**20, evaluate=False))
/// 24999999999999999996
#[pyfunction]
#[pyo3(signature = (p, n, **limits))]
pub fn multiplicity<'py>(
    p: &Bound<'py, PyAny>,
    n: &Bound<'py, PyAny>,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, p) = (p.py(), integer_argument(p)?);
    let limits = read_limits(limits)?;
    if let Some(m) = factorial_of(n) {
        let work = |limits: &Limits| sorrel_prime::multiplicity_in_factorial(&p, &m, limits);
        return write_integer(py, &run(py, limits, work)?);
    }
    let (above, below) = fraction_parts(n)?;
    let times = |n| run(py, limits.clone(), |limits| sorrel_prime::multiplicity(&p, n, limits));
    write_integer(py, &(Integer::from(times(&above)?.0) - Integer::from(times(&below)?.0)))
}

/// What the factorial of an integer is taken of, if `n` is one that was left as it is.
fn factorial_of(n: &Bound<'_, PyAny>) -> Option<Integer> {
    let formula = n.cast::<PyExpr>().ok()?;
    let Kind::Function(name, arguments) = formula.get().0.kind() else { return None };
    let [m] = arguments.as_slice() else { return None };
    let m = m.as_number().and_then(Fraction::to_integer)?;
    (&**name == "factorial" && !m.is_negative()).then(|| m.clone())
}

/// How often `p` divides the product of the numbers from 1 to `n`, without that product.
///
/// >>> from sorrel import multiplicity_in_factorial
/// >>> multiplicity_in_factorial(10, 25)  # 25! ends with 6 zeros
/// 6
#[pyfunction]
#[pyo3(signature = (p, n, **limits))]
pub fn multiplicity_in_factorial<'py>(
    p: &Bound<'py, PyAny>,
    n: &Bound<'py, PyAny>,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let (py, p, n) = (p.py(), integer_argument(p)?, integer_argument(n)?);
    let work = |limits: &Limits| sorrel_prime::multiplicity_in_factorial(&p, &n, limits);
    write_integer(py, &run(py, read_limits(limits)?, work)?)
}

/// An argument that has to be an integer. A formula may stand for one, and SymPy can say more about
/// it than Sorrel, so it is refused by name.
pub(crate) fn integer_argument(object: &Bound<'_, PyAny>) -> PyResult<Integer> {
    if object.is_instance_of::<PyExpr>() {
        let what = format!("a formula where an integer is needed: {object}");
        return Err(Failure(Error::unsupported(what)).into());
    }
    whole_argument(object)
}

/// The two numbers of a fraction, or a whole number and 1.
pub(crate) fn fraction_parts(object: &Bound<'_, PyAny>) -> PyResult<(Integer, Integer)> {
    if object.hasattr("denominator")? && !object.hasattr("__index__")? {
        let part = |name| integer_argument(&object.getattr(name)?);
        return Ok((part("numerator")?, part("denominator")?));
    }
    Ok((integer_argument(object)?, Integer::ONE))
}

/// Whether `n` is the square of an integer. `prep` is there for SymPy's sake and changes nothing.
///
/// >>> from sorrel import is_square
/// >>> is_square(25), is_square(26), is_square(-4)
/// (True, False, False)
#[pyfunction]
#[pyo3(signature = (n, prep=true))]
pub fn is_square(n: &Bound<'_, PyAny>, prep: bool) -> PyResult<bool> {
    let _ = prep;
    Ok(integer_argument(n)?.is_square())
}

/// How many ways there are to write `n` as a sum of positive numbers.
///
/// >>> from sorrel import npartitions
/// >>> npartitions(25)
/// 1958
#[pyfunction]
#[pyo3(signature = (n, **limits))]
pub fn npartitions<'py>(n: &Bound<'py, PyAny>, limits: Option<&Bound<'py, PyDict>>) -> Answer<'py> {
    let (py, n) = (n.py(), integer_argument(n)?);
    if n.is_negative() {
        return write_integer(py, &Integer::ZERO);
    }
    let count = word_bound(&n, "the number of partitions of")?;
    let found = run(py, read_limits(limits)?, |limits| sorrel_prime::partitions(count, limits))?;
    write_integer(py, &found)
}

/// The greatest common divisor of any number of integers.
///
/// >>> from sorrel import igcd
/// >>> igcd(2, 4), igcd(5, 10, 15)
/// (2, 5)
#[pyfunction]
#[pyo3(signature = (*numbers))]
pub fn igcd<'py>(numbers: &Bound<'py, PyTuple>) -> Answer<'py> {
    together(numbers, "igcd", |a, b, limits| a.gcd_within(b, limits))
}

/// The least common multiple of any number of integers.
///
/// >>> from sorrel import ilcm
/// >>> ilcm(5, 10), ilcm(5, 10, 15)
/// (10, 30)
#[pyfunction]
#[pyo3(signature = (*numbers))]
pub fn ilcm<'py>(numbers: &Bound<'py, PyTuple>) -> Answer<'py> {
    together(numbers, "ilcm", |a, b, limits| {
        let divisor = a.gcd_within(b, limits)?;
        match divisor.is_zero() {
            true => Ok(divisor),
            false => Ok(a.truncated(&divisor, limits)?.0.multiply(b, limits)?.abs()),
        }
    })
}

/// Puts the numbers of a call together, two at a time.
fn together<'py>(
    numbers: &Bound<'py, PyTuple>,
    name: &str,
    step: impl Fn(&Integer, &Integer, &Limits) -> Result<Integer> + Sync,
) -> Answer<'py> {
    let py = numbers.py();
    if numbers.len() < 2 {
        let why = format!("{name}() takes at least 2 arguments ({} given)", numbers.len());
        return Err(PyTypeError::new_err(why));
    }
    let mut found: Option<Integer> = None;
    for number in numbers.iter() {
        let number = integer_argument(&number)?;
        found = Some(match found {
            None => number,
            Some(first) => run(py, Limits::none(), |limits| step(&first, &number, limits))?,
        });
    }
    write_integer(py, &found.unwrap_or(Integer::ZERO))
}

/// The largest integer whose `n`-th power is not above `y`, and whether it is a root exactly.
///
/// >>> from sorrel import integer_nthroot
/// >>> integer_nthroot(16, 2), integer_nthroot(26, 2)
/// ((4, True), (5, False))
#[pyfunction]
#[pyo3(signature = (y, n, **limits))]
pub fn integer_nthroot<'py>(
    y: &Bound<'py, PyAny>,
    n: u64,
    limits: Option<&Bound<'py, PyDict>>,
) -> PyResult<(Bound<'py, PyAny>, bool)> {
    let (py, y) = (y.py(), integer_argument(y)?);
    if y.is_negative() {
        return Err(PyValueError::new_err("y must be nonnegative"));
    }
    if n == 0 {
        return Err(PyValueError::new_err("n must be positive"));
    }
    let (root, is_exact) = run(py, read_limits(limits)?, |limits| y.root(n, limits))?;
    Ok((write_integer(py, &root)?, is_exact))
}
