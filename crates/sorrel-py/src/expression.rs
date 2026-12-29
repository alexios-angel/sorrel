//! The classes for expressions and symbols.

use crate::convert::to_expression;
use crate::element::{Answer, whole_argument, with_value, wrap};
use crate::errors::{Failure, Unsupported};
use crate::operators::integer;
use crate::poly::read_generators;
use crate::rings::{Element, Listed};
use crate::work::{read_limits, run};
use pyo3::basic::CompareOp;
use pyo3::exceptions::{PyAttributeError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyList, PySet, PyString, PyTuple};
use sorrel_base::{Error, Limits, Result, Stop};
use sorrel_expr::{
    Change, Collect, Constant, Expr, Factoring, Facts, Hints, Kind, Names, absolute, call, sorted,
};
use sorrel_int::Fraction;
use sorrel_ring::QQ;
use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::{Arc, Mutex, PoisonError};

/// An expression with symbols, such as `2*x**2 + y`.
///
/// Computing with symbols gives expressions. Equal terms are added up and equal bases multiplied by
/// themselves. Everything else, such as multiplying out, happens on request.
///
/// >>> from sorrel import symbols
/// >>> x, y = symbols("x y")
/// >>> x + y + x, (x + 1)**2 * (x + 1), x*y/3
/// (2*x + y, (x + 1)**3, x*y/3)
#[pyclass(name = "Expr", module = "sorrel", subclass, frozen)]
pub struct PyExpr(pub Expr);

/// A letter or a word that stands for something.
///
/// What is known about it can be said by name: `complex`, `real`, `rational`, `irrational`, `integer`,
/// `even`, `odd`, `positive`, `negative`, `nonnegative`, `nonpositive`, `zero`, `nonzero`, `prime`,
/// `composite` and `imaginary`. Then more can be made simpler. Two symbols with the same name are the same if
/// the same is known about them.
///
/// >>> from sorrel import Symbol, sqrt
/// >>> x, p = Symbol("x"), Symbol("p", positive=True)
/// >>> sqrt(x**2), sqrt(p**2)
/// (sqrt(x**2), p)
/// >>> p.is_real, p.is_zero, p.is_integer
/// (True, False, None)
#[pyclass(name = "Symbol", module = "sorrel", extends = PyExpr, frozen)]
pub struct PySymbol;

/// The Python object for an expression. A number is an object of the ring it is from.
pub fn wrap_expr(py: Python<'_>, expr: Expr) -> Answer<'_> {
    if let Some(number) = expr.as_number() {
        return wrap(
            py,
            match number.to_integer() {
                Some(n) => integer(n.clone()),
                None => Listed::keep(Element { ring: Arc::new(QQ), value: number.clone() }),
            },
        );
    }
    let is_symbol = matches!(expr.kind(), Kind::Symbol(_));
    let expr = PyClassInitializer::from(PyExpr(expr));
    Ok(if is_symbol {
        Bound::new(py, expr.add_subclass(PySymbol))?.into_any()
    } else {
        Bound::new(py, expr)?.into_any()
    })
}

/// Several expressions as a tuple.
pub fn wrap_tuple(py: Python<'_>, exprs: Vec<Expr>) -> PyResult<Bound<'_, PyTuple>> {
    let objects = exprs.into_iter().map(|expr| wrap_expr(py, expr));
    PyTuple::new(py, objects.collect::<PyResult<Vec<_>>>()?)
}

/// An object as an expression, if it is one or an exact number.
pub fn read_expr(object: &Bound<'_, PyAny>) -> PyResult<Option<Expr>> {
    if let Ok(expr) = object.cast::<PyExpr>() {
        return Ok(Some(expr.get().0.clone()));
    }
    Ok(with_value(object, |value| Ok(to_expression(value)))?.flatten())
}

/// An argument that has to be an expression. It may be written as text.
pub fn expr_argument(object: &Bound<'_, PyAny>) -> PyResult<Expr> {
    if let Ok(text) = object.cast::<PyString>() {
        return Ok(Expr::read(text.to_str()?, &Limits::none()).map_err(Failure)?);
    }
    let why = || PyTypeError::new_err(format!("{object} is not an expression"));
    read_expr(object)?.ok_or_else(why)
}

/// Reads an expression from text. `names` says what some names stand for.
#[pyfunction]
#[pyo3(signature = (text, names=None, decimals_are_exact=false, **limits))]
pub fn read_expression<'py>(
    text: &Bound<'py, PyString>,
    names: Option<&Bound<'py, PyDict>>,
    decimals_are_exact: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let mut known = HashMap::new();
    for (name, meaning) in names.into_iter().flatten() {
        if let Some(meaning) = read_expr(&meaning)? {
            known.insert(name.extract::<String>()?, meaning);
        }
    }
    let (py, text) = (text.py(), text.to_str()?);
    let expr = run(py, read_limits(limits)?, |limits| {
        let meaning = |name: &str| known.get(name).cloned();
        Expr::read_with(text, &Names { meaning: &meaning, decimals_are_exact, limits })
    })?;
    wrap_expr(py, expr)
}

/// The value of a function that is given by its name, such as `binomial`. A name without a meaning gives an
/// expression with an unknown function, and so does any name with `evaluate=False`.
#[pyfunction]
#[pyo3(signature = (name, *arguments, evaluate=true, **limits))]
pub fn call_function<'py>(
    name: &str,
    arguments: &Bound<'py, PyTuple>,
    evaluate: bool,
    limits: Option<&Bound<'py, PyDict>>,
) -> Answer<'py> {
    let py = arguments.py();
    let parts = arguments.iter().map(|x| expr_argument(&x)).collect::<PyResult<Vec<_>>>()?;
    if !evaluate {
        return wrap_expr(py, Expr::function(name, parts).map_err(Failure)?);
    }
    wrap_expr(py, run(py, read_limits(limits)?, |limits| call(name, &parts, limits))?)
}

/// The expressions in the order in which they are printed.
#[pyfunction]
pub fn in_order<'py>(exprs: &Bound<'py, PyAny>) -> PyResult<Bound<'py, PyTuple>> {
    let list = exprs.try_iter()?.map(|x| expr_argument(&x?)).collect::<PyResult<Vec<_>>>()?;
    wrap_tuple(exprs.py(), sorted(list).map_err(Failure)?)
}

/// What `expand` was asked for besides the hints for the core.
#[derive(Default)]
struct Wishes {
    /// Expand only what is above and below the fraction line, or only one of the two.
    above: bool,
    below: bool,
    modulus: Option<sorrel_int::Integer>,
}

/// Reads the hints of `expand`, and takes them out of the options.
fn read_hints(options: Option<&Bound<'_, PyDict>>) -> PyResult<(Hints, Wishes, Limits)> {
    let (mut hints, mut wishes) = (Hints::default(), Wishes::default());
    let Some(options) = options else { return Ok((hints, wishes, Limits::none())) };
    let rest = PyDict::new(options.py());
    for (name, value) in options {
        let is_wanted = value.is_truthy()?;
        match name.extract::<String>()?.as_str() {
            "seconds" | "megabytes" | "threads" => rest.set_item(name, value)?,
            "deep" => hints.deep = is_wanted,
            "mul" => hints.mul = is_wanted,
            "multinomial" => hints.multinomial = is_wanted,
            "power_base" => hints.power_base = is_wanted,
            "power_exp" => hints.power_exp = is_wanted,
            "force" => hints.force = is_wanted,
            "frac" if is_wanted => (wishes.above, wishes.below) = (true, true),
            "numer" => wishes.above |= is_wanted,
            "denom" => wishes.below |= is_wanted,
            "modulus" if !value.is_none() => wishes.modulus = Some(whole_argument(&value)?),
            // There are no logarithms that could be expanded, and `basic` never did anything in SymPy.
            "log" | "basic" | "modulus" => {}
            other if is_wanted => {
                return Err(Unsupported::new_err(format!("the hint {other} of expand")));
            }
            _ => {}
        }
    }
    Ok((hints, wishes, read_limits(Some(&rest))?))
}

fn expanded(f: &Expr, hints: &Hints, wishes: &Wishes, limits: &Limits) -> Result<Expr> {
    if !wishes.above && !wishes.below {
        let result = f.expand_with(hints, limits)?;
        return wishes.modulus.as_ref().map_or(Ok(result.clone()), |n| result.reduce(n));
    }
    let (mut above, mut below) = f.fraction(limits)?;
    if wishes.above {
        above = above.expand_with(hints, limits)?;
    }
    if wishes.below {
        below = below.expand_with(hints, limits)?;
    }
    above.over(&below)
}

/// What `diff` was asked for: symbols, and how many times each.
fn read_steps(f: &Expr, variables: &Bound<'_, PyTuple>) -> PyResult<Vec<(Expr, u64)>> {
    let mut steps: Vec<(Expr, u64)> = Vec::new();
    for object in variables {
        if let Ok(pair) = object.cast::<PyTuple>() {
            let (x, times) = (pair.get_item(0)?, pair.get_item(1)?.extract()?);
            steps.push((expr_argument(&x)?, times));
            continue;
        }
        let x = expr_argument(&object)?;
        match (x.as_number(), steps.last_mut()) {
            (None, _) => steps.push((x, 1)),
            (Some(_), Some(last)) => last.1 = object.extract()?,
            (Some(_), None) => {}
        }
    }
    let has_symbols = !variables.is_empty();
    if let Some((x, _)) = steps.iter().find(|(x, _)| !matches!(x.kind(), Kind::Symbol(_))) {
        return Err(PyValueError::new_err(format!("{x} is not a symbol")));
    }
    if !has_symbols {
        let mut symbols = f.symbols().into_iter();
        match (symbols.next(), symbols.next()) {
            (Some(x), None) => steps.push((x, 1)),
            (None, _) => {}
            _ => return Err(PyValueError::new_err(format!("{f} has several symbols. Name one"))),
        }
        if steps.is_empty() {
            return Ok(vec![(Expr::symbol("x"), 1)]);
        }
    }
    Ok(steps)
}

fn derivative(f: &Expr, steps: &[(Expr, u64)], limits: &Limits) -> Result<Expr> {
    let mut result = f.clone();
    for x in steps.iter().flat_map(|(x, times)| (0..*times).map(move |_| x)) {
        if result == Expr::integer(0) {
            break;
        }
        result = result.derivative(x, limits)?;
    }
    Ok(result)
}

/// The pairs that `subs` got: two arguments, a dict, or a list of pairs. A dict has no order, so that larger
/// expressions are replaced first, as in SymPy.
fn read_pairs(arguments: &Bound<'_, PyTuple>) -> PyResult<Vec<(Expr, Expr)>> {
    if arguments.len() == 2 {
        let (old, new) = (arguments.get_item(0)?, arguments.get_item(1)?);
        return Ok(vec![(expr_argument(&old)?, expr_argument(&new)?)]);
    }
    if arguments.len() != 1 {
        return Err(PyTypeError::new_err(
            "write subs(old, new), or give a dict or a list of pairs",
        ));
    }
    let list = arguments.get_item(0)?;
    let is_dict = list.hasattr("items")?;
    let list = if is_dict { list.call_method0("items")? } else { list };
    let mut pairs = Vec::new();
    for pair in list.try_iter()? {
        let (old, new): (Bound<'_, PyAny>, Bound<'_, PyAny>) = pair?.extract()?;
        pairs.push((expr_argument(&old)?, expr_argument(&new)?));
    }
    if is_dict {
        let order = sorted(pairs.iter().map(|(old, _)| old.clone()).collect()).map_err(Failure)?;
        let place = |old: &Expr| order.iter().position(|other| other == old);
        pairs.sort_by_key(|(old, _)| (u32::MAX - old.size(), place(old)));
    }
    Ok(pairs)
}

/// One expression, or several in a list, a tuple or a set.
fn read_parts(object: &Bound<'_, PyAny>) -> PyResult<Vec<Expr>> {
    if object.is_instance_of::<PyList>() || object.is_instance_of::<PyTuple>() {
        return object.try_iter()?.map(|part| expr_argument(&part?)).collect();
    }
    if object.is_instance_of::<PySet>() {
        let parts = object.try_iter()?.map(|part| expr_argument(&part?));
        return Ok(sorted(parts.collect::<PyResult<_>>()?).map_err(Failure)?);
    }
    Ok(vec![expr_argument(object)?])
}

/// What a function from Python makes of an expression. Its exception is kept, because the core has no place
/// for it.
fn call_python(func: &Py<PyAny>, argument: &Expr, raised: &Mutex<Option<PyErr>>) -> Result<Expr> {
    Python::attach(|py| {
        let answer = func.bind(py).call1((wrap_expr(py, argument.clone())?,))?;
        expr_argument(&answer)
    })
    .map_err(|error| {
        *raised.lock().unwrap_or_else(PoisonError::into_inner) = Some(error);
        Error::Stopped(Stop::Interrupted)
    })
}

/// What `collect` gives: an expression, or a dict from the powers to the rest.
enum Collected {
    Whole(Expr),
    Table(Vec<(Expr, Expr)>),
}

impl Collected {
    fn wrap(self, py: Python<'_>) -> Answer<'_> {
        let rows = match self {
            Collected::Whole(f) => return wrap_expr(py, f),
            Collected::Table(rows) => rows,
        };
        let table = PyDict::new(py);
        for (power, rest) in rows {
            table.set_item(wrap_expr(py, power)?, wrap_expr(py, rest)?)?;
        }
        Ok(table.into_any())
    }
}

fn collected(
    f: &Expr,
    parts: &[Expr],
    is_table: bool,
    exact: Option<bool>,
    change: Option<Change<'_>>,
    limits: &Limits,
) -> Result<Collected> {
    let collect = Collect { exact: exact == Some(true), change };
    if is_table {
        return collect.table(f, parts, limits).map(Collected::Table);
    }
    let whole = match exact {
        None => collect.with_products(f, parts, limits),
        Some(_) => collect.apply(f, parts, limits),
    };
    whole.map(Collected::Whole)
}

impl PyExpr {
    /// The answer of an operator. This expression is on the right if Python asked the other object first.
    fn operate<'py>(
        &self,
        other: &Bound<'py, PyAny>,
        is_on_the_right: bool,
        work: fn(&Expr, &Expr, &Limits) -> Result<Expr>,
    ) -> Answer<'py> {
        let py = other.py();
        let Some(other) = read_expr(other)? else {
            return Ok(py.NotImplemented().into_bound(py));
        };
        let (a, b) = if is_on_the_right { (&other, &self.0) } else { (&self.0, &other) };
        wrap_expr(py, run(py, Limits::none(), |limits| work(a, b, limits))?)
    }
}

/// Says by its name what expressions can't do yet.
fn refuse<T>(what: &str) -> PyResult<T> {
    Err(Failure(Error::unsupported(what)).into())
}

#[pymethods]
impl PyExpr {
    #[new]
    #[pyo3(signature = (*_arguments))]
    fn new(_arguments: &Bound<'_, PyTuple>) -> PyResult<PyExpr> {
        refuse("classes that are derived from Expr. Expressions come from symbols and operators")
    }

    /// The direct parts: the terms of a sum, the factors of a product, the base and the exponent of a power,
    /// or the arguments of a function.
    ///
    /// >>> from sorrel.abc import x, y
    /// >>> (x + 2*y).args, (x**2).args, x.args
    /// ((x, 2*y), (x, 2), ())
    #[getter]
    fn args<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyTuple>> {
        wrap_tuple(py, self.0.parts().map_err(Failure)?)
    }

    /// The symbols in the expression.
    ///
    /// >>> from sorrel.abc import x, y
    /// >>> (x + y - x).free_symbols
    /// {y}
    #[getter]
    fn free_symbols<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PySet>> {
        let symbols = self.0.symbols().into_iter().map(|x| wrap_expr(py, x));
        PySet::new(py, symbols.collect::<PyResult<Vec<_>>>()?)
    }

    /// Multiplies everything out, or only what the hints allow.
    ///
    /// The hints `mul`, `multinomial`, `power_base` and `power_exp` are on, and can be switched off. `frac`,
    /// `numer` and `denom` expand above and below the fraction line. With `modulus` the coefficients are
    /// reduced.
    ///
    /// >>> from sorrel.abc import x, y
    /// >>> ((x + y)**2 * x).expand()
    /// x**3 + 2*x**2*y + x*y**2
    /// >>> ((x + y)**2 * x).expand(multinomial=False)
    /// x*(x + y)**2
    /// >>> ((3*x + 1)**2).expand(modulus=5)
    /// 4*x**2 + x + 1
    #[pyo3(signature = (**hints))]
    fn expand<'py>(&self, py: Python<'py>, hints: Option<&Bound<'py, PyDict>>) -> Answer<'py> {
        let (hints, wishes, limits) = read_hints(hints)?;
        wrap_expr(py, run(py, limits, |limits| expanded(&self.0, &hints, &wishes, limits))?)
    }

    /// The derivative. Without a symbol, there has to be only one in the expression.
    ///
    /// >>> from sorrel.abc import x, y
    /// >>> (x**3 * y).diff(x), (x**3 * y).diff(x, 2, y), (x**5).diff()
    /// (3*x**2*y, 6*x, 5*x**4)
    #[pyo3(signature = (*variables, **limits))]
    fn diff<'py>(
        &self,
        variables: &Bound<'py, PyTuple>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, steps) = (variables.py(), read_steps(&self.0, variables)?);
        wrap_expr(py, run(py, read_limits(limits)?, |limits| derivative(&self.0, &steps, limits))?)
    }

    /// Puts something else in the place of a part.
    ///
    /// Several replacements come as a dict or as a list of pairs. They happen one after the other, or at the
    /// same time with `simultaneous=True`. Parts of products and powers are found too.
    ///
    /// >>> from sorrel.abc import x, y, z
    /// >>> (x**2 + y).subs(x, 3), (x**4 + x**2).subs(x**2, z), (x/y).subs({x: 6, y: 4})
    /// (y + 9, z**2 + z, QQ(3, 2))
    /// >>> (x - y).subs({x: y, y: x}, simultaneous=True)
    /// -x + y
    #[pyo3(signature = (*arguments, simultaneous=false, **limits))]
    fn subs<'py>(
        &self,
        arguments: &Bound<'py, PyTuple>,
        simultaneous: bool,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, pairs) = (arguments.py(), read_pairs(arguments)?);
        wrap_expr(
            py,
            run(py, read_limits(limits)?, |limits| {
                self.0.substitute_all(&pairs, simultaneous, limits)
            })?,
        )
    }

    /// Replaces whole parts only, all at the same time.
    ///
    /// >>> from sorrel.abc import x, y, z
    /// >>> (x**4 + x**2).xreplace({x**2: z}), (x + y).xreplace({x: y, y: x})
    /// (x**4 + z, x + y)
    #[pyo3(signature = (rule, **limits))]
    fn xreplace<'py>(
        &self,
        rule: &Bound<'py, PyDict>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let mut rules = HashMap::new();
        for (old, new) in rule {
            rules.insert(expr_argument(&old)?, expr_argument(&new)?);
        }
        let py = rule.py();
        wrap_expr(
            py,
            run(py, read_limits(limits)?, |limits| {
                self.0.replace_parts(&|part| rules.get(part).cloned(), limits)
            })?,
        )
    }

    /// Whether one of these is a part of the expression. A part of a sum or a product counts too.
    ///
    /// >>> from sorrel.abc import x, y, z
    /// >>> (x + y + 1).has(x + 1), (x*y).has(z)
    /// (True, False)
    #[pyo3(signature = (*parts))]
    fn has(&self, parts: &Bound<'_, PyTuple>) -> PyResult<bool> {
        for part in parts {
            if self.0.has(&expr_argument(&part)?).map_err(Failure)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Brings every sum to a common denominator and takes out what all of its terms have. Nothing is
    /// multiplied out.
    ///
    /// With `deep=True` that also happens in exponents and in the arguments of functions, and with
    /// `fraction=False` there is no common denominator.
    ///
    /// >>> from sorrel.abc import x, y
    /// >>> (1/x + 1/y).together(), (2*x**2 + 4*x*y).together()
    /// ((x + y)/(x*y), 2*x*(x + 2*y))
    #[pyo3(signature = (deep=false, fraction=true, **limits))]
    fn together<'py>(
        &self,
        py: Python<'py>,
        deep: bool,
        fraction: bool,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let work = |limits: &Limits| self.0.together(deep, fraction, limits);
        wrap_expr(py, run(py, read_limits(limits)?, work)?)
    }

    /// Puts together all terms that have the same power of one of the parts.
    ///
    /// `func` changes what stands in front of each power. With `evaluate=False` the powers and what stands in
    /// front of them come as a dict. With `exact=True` only the very same power counts, and with
    /// `exact=None` products of the parts with other factors are looked for too.
    ///
    /// >>> from sorrel.abc import a, b, x, y
    /// >>> (a*x**2 + b*x**2 + a*x + b).collect(x)
    /// a*x + b + x**2*(a + b)
    /// >>> (a*x + b*x + y).collect(x, evaluate=False)
    /// {x: a + b, 1: y}
    #[pyo3(signature = (syms, func=None, evaluate=None, exact=Some(false), **limits))]
    fn collect<'py>(
        &self,
        syms: &Bound<'py, PyAny>,
        func: Option<Py<PyAny>>,
        evaluate: Option<bool>,
        exact: Option<bool>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, parts) = (syms.py(), read_parts(syms)?);
        let raised = Mutex::new(None);
        let is_table = evaluate == Some(false);
        let done = run(py, read_limits(limits)?, |limits| {
            let call = func.as_ref().map(|func| |rest: &Expr| call_python(func, rest, &raised));
            let change = call.as_ref().map(|call| call as Change<'_>);
            collected(&self.0, &parts, is_table, exact, change, limits)
        });
        match raised.into_inner().ok().flatten() {
            Some(error) => Err(error),
            None => done?.wrap(py),
        }
    }

    /// The expression as a product of powers of polynomials without factors of their own.
    ///
    /// Without generators, everything counts as a variable that isn't a number. With them, a part that has
    /// none of them stays whole. `deep=True` also takes exponents and the arguments of functions apart, and
    /// `fraction=False` keeps sums of fractions from getting a common denominator. `square_free=True` stops
    /// at parts without square factors.
    ///
    /// >>> from sorrel.abc import x, y
    /// >>> (x**3 - x*y**2).factor(), (1/x - 1/y).factor(), (x**2*y - y).factor(y)
    /// (x*(x - y)*(x + y), -(x - y)/(x*y), y*(x**2 - 1))
    /// >>> (x**3 - x**2 - x + 1).factor(square_free=True)
    /// (x - 1)**2*(x + 1)
    #[pyo3(signature = (*gens, deep=false, fraction=true, square_free=false, **limits))]
    fn factor<'py>(
        &self,
        gens: &Bound<'py, PyTuple>,
        deep: bool,
        fraction: bool,
        square_free: bool,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let generators = read_generators(gens)?;
        let how = Factoring { generators, square_free, keeps_sums: !fraction };
        let (py, work) = (gens.py(), if deep { Factoring::apply_deep } else { Factoring::apply });
        wrap_expr(py, run(py, read_limits(limits)?, |limits| work(&how, &self.0, limits))?)
    }

    /// The expression as one quotient in lowest terms, multiplied out above and below the line.
    ///
    /// The generators say what counts as a variable. Without any, everything does that isn't a number.
    ///
    /// >>> from sorrel.abc import x, y
    /// >>> ((x**2 - 1)/(x + 1)).cancel(), (1/x + 1/y).cancel()
    /// (x - 1, (x + y)/(x*y))
    #[pyo3(signature = (*gens, **limits))]
    fn cancel<'py>(
        &self,
        gens: &Bound<'py, PyTuple>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, gens) = (gens.py(), read_generators(gens)?);
        wrap_expr(py, run(py, read_limits(limits)?, |limits| self.0.cancel(&gens, limits))?)
    }

    /// Numerator and denominator, just as they are written. With `exact=True` only a negative number as an
    /// exponent puts something below the line.
    ///
    /// >>> from sorrel.abc import x, y
    /// >>> (x/(2*y**2)).fraction(), (2**(-x)).fraction(), (2**(-x)).fraction(exact=True)
    /// ((x, 2*y**2), (1, 2**x), (2**(-x), 1))
    #[pyo3(signature = (*, exact=false))]
    fn fraction<'py>(&self, py: Python<'py>, exact: bool) -> PyResult<Bound<'py, PyTuple>> {
        let limits = Limits::none();
        let parts = if exact { self.0.written_fraction(&limits) } else { self.0.fraction(&limits) };
        let (above, below) = parts.map_err(Failure)?;
        wrap_tuple(py, vec![above, below])
    }

    /// -1, 0 or 1, depending on which of two expressions comes first when they are printed in order.
    ///
    /// >>> from sorrel.abc import x, y
    /// >>> x.compare(y), x.compare(x), y.compare(x)
    /// (-1, 0, 1)
    fn compare(&self, other: &Bound<'_, PyAny>) -> PyResult<i8> {
        let other = expr_argument(other)?;
        if self.0 == other {
            return Ok(0);
        }
        let first = &sorted(vec![self.0.clone(), other]).map_err(Failure)?[0];
        Ok(if *first == self.0 { -1 } else { 1 })
    }

    /// Whether the expression is a number, though maybe one with roots or constants in it.
    ///
    /// >>> from sorrel import pi, sqrt
    /// >>> from sorrel.abc import x
    /// >>> (pi + sqrt(2)).is_number, x.is_number
    /// (True, False)
    #[getter]
    fn is_number(&self) -> bool {
        self.0.symbols().is_empty() && !self.0.has_unknown_function()
    }

    /// `x.is_positive` and the like: true, false, or `None` when it isn't known.
    fn __getattr__(&self, name: &str) -> PyResult<Option<bool>> {
        let fact = name.strip_prefix("is_").filter(|fact| Facts::new(&[(fact, true)]).is_ok());
        let no_such =
            || PyAttributeError::new_err(format!("expressions have no attribute {name:?}"));
        Ok(self.0.facts().is(fact.ok_or_else(no_such)?))
    }

    fn __add__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, false, |a, b, _| a.plus(b))
    }
    fn __radd__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, true, |a, b, _| a.plus(b))
    }
    fn __sub__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, false, |a, b, _| a.minus(b))
    }
    fn __rsub__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, true, |a, b, _| a.minus(b))
    }
    fn __mul__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, false, |a, b, _| a.times(b))
    }
    fn __rmul__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, true, |a, b, _| a.times(b))
    }
    fn __truediv__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, false, |a, b, _| a.over(b))
    }
    fn __rtruediv__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, true, |a, b, _| a.over(b))
    }
    fn __pow__<'py>(
        &self,
        power: &Bound<'py, PyAny>,
        modulus: Option<&Bound<'py, PyAny>>,
    ) -> Answer<'py> {
        if modulus.is_some() {
            return refuse("powers of expressions modulo something");
        }
        self.operate(power, false, Expr::power)
    }
    fn __rpow__<'py>(
        &self,
        base: &Bound<'py, PyAny>,
        _modulus: Option<&Bound<'py, PyAny>>,
    ) -> Answer<'py> {
        self.operate(base, true, Expr::power)
    }
    fn __mod__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, false, |_, _, _| {
            Err(Error::unsupported("the remainder of an expression, which SymPy calls Mod"))
        })
    }
    fn __rmod__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, true, |_, _, _| {
            Err(Error::unsupported("the remainder of an expression, which SymPy calls Mod"))
        })
    }
    fn __floordiv__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, false, |_, _, _| Err(Error::unsupported("the function floor")))
    }
    fn __rfloordiv__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.operate(other, true, |_, _, _| Err(Error::unsupported("the function floor")))
    }
    fn __xor__(&self, _other: &Bound<'_, PyAny>) -> PyResult<()> {
        crate::element::no_exclusive_or()
    }
    fn __rxor__(&self, _other: &Bound<'_, PyAny>) -> PyResult<()> {
        crate::element::no_exclusive_or()
    }

    fn __neg__<'py>(&self, py: Python<'py>) -> Answer<'py> {
        wrap_expr(py, self.0.negated().map_err(Failure)?)
    }
    fn __pos__(own: Bound<'_, Self>) -> Bound<'_, Self> {
        own
    }
    fn __abs__<'py>(&self, py: Python<'py>) -> Answer<'py> {
        wrap_expr(py, absolute(&self.0, &Limits::none()).map_err(Failure)?)
    }

    fn __richcmp__<'py>(&self, other: &Bound<'py, PyAny>, sign: CompareOp) -> Answer<'py> {
        let py = other.py();
        let is_equal = match read_expr(other) {
            Ok(Some(other)) => self.0 == other,
            Ok(None) => return Ok(py.NotImplemented().into_bound(py)),
            // A rounded number is never the same as an exact expression.
            Err(error) if error.is_instance_of::<PyTypeError>(py) => false,
            Err(error) => return Err(error),
        };
        let answer = match sign {
            CompareOp::Eq => is_equal,
            CompareOp::Ne => !is_equal,
            _ => return refuse("inequalities between expressions"),
        };
        Ok(answer.into_pyobject(py)?.to_owned().into_any())
    }
    fn __hash__(&self) -> u64 {
        let mut hasher = DefaultHasher::new();
        self.0.hash(&mut hasher);
        hasher.finish()
    }

    fn __str__(&self) -> String {
        self.0.to_string()
    }
    /// Python code that gives the same expression.
    fn __repr__(&self) -> PyResult<String> {
        Ok(self.0.to_code().map_err(Failure)?)
    }
}

/// What a symbol was said to be. What says nothing new is left out.
fn read_facts(assumptions: Option<&Bound<'_, PyDict>>) -> PyResult<Facts> {
    let mut given = Vec::new();
    for (name, value) in assumptions.into_iter().flatten() {
        let (name, holds) = (name.extract::<String>()?, value.is_truthy()?);
        let is_always_true = matches!(name.as_str(), "commutative" | "finite");
        if !value.is_none() && !(is_always_true && holds) {
            given.push((name, holds));
        }
    }
    let given: Vec<(&str, bool)> =
        given.iter().map(|(name, holds)| (name.as_str(), *holds)).collect();
    Ok(Facts::new(&given).map_err(Failure)?)
}

#[pymethods]
impl PySymbol {
    #[new]
    #[pyo3(signature = (name, **assumptions))]
    fn new(
        name: &str,
        assumptions: Option<&Bound<'_, PyDict>>,
    ) -> PyResult<PyClassInitializer<PySymbol>> {
        let symbol = Expr::symbol_with(name, read_facts(assumptions)?);
        Ok(PyClassInitializer::from(PyExpr(symbol)).add_subclass(PySymbol))
    }

    /// The name, which is what gets printed.
    ///
    /// >>> from sorrel import Symbol
    /// >>> Symbol("alpha").name
    /// 'alpha'
    #[getter]
    fn name(own: &Bound<'_, Self>) -> String {
        own.as_super().get().0.to_string()
    }

    /// Everything that is known about the symbol.
    ///
    /// >>> from sorrel import Symbol
    /// >>> Symbol("n", odd=True).assumptions0["integer"]
    /// True
    #[getter]
    fn assumptions0<'py>(own: &Bound<'py, Self>) -> PyResult<Bound<'py, PyDict>> {
        let facts = PyDict::new(own.py());
        for (name, holds) in own.as_super().get().0.facts().list() {
            facts.set_item(name, holds)?;
        }
        Ok(facts)
    }
}

/// The numbers that have a name.
pub fn add_constants(module: &Bound<'_, PyModule>) -> PyResult<()> {
    for (name, constant) in [("pi", Constant::Pi), ("E", Constant::E), ("I", Constant::I)] {
        module.add(name, wrap_expr(module.py(), Expr::constant(constant))?)?;
    }
    Ok(())
}

/// A number to a power that is a fraction, which is a root: `2**QQ(1, 2)` is `sqrt(2)`.
pub fn root<'py>(py: Python<'py>, base: &Expr, power: &Fraction) -> Answer<'py> {
    let power = Expr::number(power.clone());
    wrap_expr(py, run(py, Limits::none(), |limits| base.power(&power, limits))?)
}
