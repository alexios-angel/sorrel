//! The class for matrices.

use crate::arrays;
use crate::convert::{Convert, Kind, common, convert, with_quotients, with_variable};
use crate::element::{Answer, whole_argument, with_value, wrap};
use crate::entries::{self, move_to, move_together, places, ring_in, same, with_fractions};
use crate::errors::Failure;
use crate::operators::{Operation, integer, operate, ring_of};
use crate::ring::PyRing;
use crate::rings::{AnyMatrix, AnyRing, Element, Listed, MatrixOver, Value, Variables, each};
use crate::work::{read_limits, run, run_if_long};
use pyo3::basic::CompareOp;
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyIterator, PyList, PyTuple};
use sorrel_base::Error;
use sorrel_int::Integer;
use sorrel_matrix::{Echelon, Matrix};
use sorrel_ring::Ring;
use std::sync::{Arc, Mutex, PoisonError};

/// A matrix over a ring.
///
/// Without a ring, it is over the smallest one that has all entries. The entries come as a list of rows, as
/// an array of NumPy, or as the numbers of rows and columns with a list or a function.
///
/// >>> from sorrel import GF, Matrix, QQ
/// >>> m = Matrix([[1, 2], [3, 4]])
/// >>> m.det(), m[0, 1], m * m == m ** 2
/// (-2, 2, True)
/// >>> m.inv()
/// Matrix(QQ, [
/// [-2, 1],
/// [QQ(3, 2), QQ(-1, 2)]])
/// >>> print(Matrix(GF(7), 2, 2, lambda i, j: i - j))
/// Matrix([[0, 6], [1, 0]])
#[pyclass(name = "Matrix", module = "sorrel", frozen)]
pub struct PyMatrix(Mutex<Arc<AnyMatrix>>);

/// The Python object for a matrix.
pub fn to_python(py: Python<'_>, matrix: AnyMatrix) -> Answer<'_> {
    Ok(Bound::new(py, PyMatrix(Mutex::new(Arc::new(matrix))))?.into_any())
}

/// The Python object for the matrix that some code makes, over the same ring as the one it is given.
macro_rules! new_matrix {
    ($py:expr, $matrix:expr, $a:ident => $body:expr) => {
        to_python($py, each!(AnyMatrix, &*$matrix, $a => $a.with($body)))
    };
}

/// A list of entries of a matrix as Python objects.
fn wrap_all<'py, 'a, R: Listed>(
    py: Python<'py>,
    a: &MatrixOver<R>,
    entries: impl Iterator<Item = &'a R::Element>,
) -> PyResult<Bound<'py, PyList>> {
    let objects = entries.map(|x| wrap(py, a.entry(x.clone())));
    PyList::new(py, objects.collect::<PyResult<Vec<_>>>()?)
}

/// `[1, 2], [3, 4]`, with the text of each entry and something else than a space between the rows.
fn text_of<E>(matrix: &Matrix<E>, between: &str, show: impl Fn(&E) -> String) -> String {
    let row = |i| format!("[{}]", matrix.row(i).iter().map(&show).collect::<Vec<_>>().join(", "));
    (0..matrix.rows()).map(row).collect::<Vec<_>>().join(&format!(",{between}"))
}

impl PyMatrix {
    /// The matrix as it is now. When somebody changes an entry meanwhile, they change a copy.
    pub fn now(&self) -> Arc<AnyMatrix> {
        Arc::clone(&self.0.lock().unwrap_or_else(PoisonError::into_inner))
    }

    /// A sum, a difference or a product of two matrices.
    fn combine<'py>(
        &self,
        operation: Operation,
        other: &Bound<'py, PyAny>,
        is_on_the_right: bool,
    ) -> Answer<'py> {
        let py = other.py();
        if other.cast::<PyMatrix>().is_err() && !other.hasattr("ndim")? {
            return Ok(py.NotImplemented().into_bound(py));
        }
        let (own, other) = (self.now(), entries::read(other, None)?);
        let [a, b] = if is_on_the_right { [other, own] } else { [own, other] };
        let [a, b] = move_together(a, b)?;
        new_matrix!(py, a, a => {
            let (space, b) = (a.space(), same(a, &b));
            let is_long = a.matrix.entries().len() > 8;
            match operation {
                Operation::Add => space.add(&a.matrix, b).map_err(Failure)?,
                Operation::Subtract => space.sub(&a.matrix, b).map_err(Failure)?,
                _ => run_if_long(py, is_long, |limits| space.multiply(&a.matrix, b, limits))?,
            }
        })
    }

    /// Every entry times a number, or divided by it. The answer is nothing if the object isn't a number.
    fn scaled<'py>(
        &self,
        factor: &Bound<'py, PyAny>,
        is_quotient: bool,
    ) -> PyResult<Option<Bound<'py, PyAny>>> {
        let py = factor.py();
        with_value(factor, |factor| {
            let own = self.now();
            let mut ring = common(&ring_in(&own), &ring_of(factor)).map_err(Failure)?;
            if is_quotient {
                ring = with_quotients(&ring).map_err(Failure)?;
            }
            let (own, factor) = (move_to(own, &ring)?, convert(factor, &ring).map_err(Failure)?);
            new_matrix!(py, own, a => {
                let factor = a.ring.take(&factor).map_err(Failure)?;
                match (is_quotient, a.ring.inverse(&factor)) {
                    (false, _) => a.space().scale(&a.matrix, &factor),
                    (true, Ok(inverse)) => a.space().scale(&a.matrix, &inverse),
                    (true, Err(_)) => {
                        a.matrix.try_map(|x| a.ring.divide(x, &factor)).map_err(Failure)?
                    }
                }
            })
        })
    }

    /// The rows and columns that an index means, and whether it is a single place.
    fn places(&self, index: &Bound<'_, PyAny>) -> PyResult<(Vec<usize>, Vec<usize>, bool)> {
        let (rows, columns) = self.shape();
        let Ok(index) = index.cast::<PyTuple>() else {
            // A single number counts the entries row by row, as in SymPy.
            let (places, _) = places(index, rows * columns)?;
            let [place] = places[..] else {
                return Err(PyTypeError::new_err("a slice needs a comma, as in m[0:2, :]"));
            };
            return Ok((vec![place / columns], vec![place % columns], true));
        };
        if index.len() != 2 {
            return Err(PyTypeError::new_err("a matrix has two indices, as in m[0, 1]"));
        }
        let (rows, is_row) = places(&index.get_item(0)?, rows)?;
        let (columns, is_column) = places(&index.get_item(1)?, columns)?;
        Ok((rows, columns, is_row && is_column))
    }

    /// Writes other values to these places. The matrix moves to a larger ring if they need it, as long as
    /// no entry changes by that.
    fn write(&self, rows: &[usize], columns: &[usize], values: Arc<AnyMatrix>) -> PyResult<()> {
        let mut own = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let (old, other) = (ring_in(&own), ring_in(&values));
        let ring = common(&old, &other).map_err(Failure)?;
        let characteristic = |ring: &AnyRing| each!(AnyRing, ring, ring => ring.characteristic());
        if characteristic(&ring) != characteristic(&old) {
            let name = each!(AnyRing, &old, ring => ring.code());
            let why = format!("this value has no place in a matrix over {name}");
            return Err(PyValueError::new_err(why));
        }
        *own = move_to(Arc::clone(&own), &ring)?;
        let values = move_to(values, &ring)?;
        each!(AnyMatrix, Arc::make_mut(&mut own), a => {
            let (width, values) = (a.matrix.columns(), same(a, &values).entries().to_vec());
            let places = rows.iter().flat_map(|i| columns.iter().map(move |j| i * width + j));
            for (place, value) in places.zip(values) {
                a.matrix.entries_mut()[place] = value;
            }
        });
        Ok(())
    }
}

#[pymethods]
impl PyMatrix {
    /// NumPy leaves the operators to this class. It would compute with numbers that overflow.
    #[classattr]
    fn __array_ufunc__() -> Option<bool> {
        None
    }

    #[new]
    #[pyo3(signature = (*arguments))]
    fn new(arguments: &Bound<'_, PyTuple>) -> PyResult<PyMatrix> {
        let mut arguments: Vec<_> = arguments.iter().collect();
        let mut ring = None;
        if let Some(Ok(first)) = arguments.first().map(|first| first.cast::<PyRing>()) {
            ring = Some(first.get().0.clone());
            arguments.remove(0);
        }
        let ring = ring.as_ref();
        let matrix = match &arguments[..] {
            [rows] => entries::read(rows, ring)?,
            [rows, columns, entries] => {
                let (rows, columns) = (rows.extract()?, columns.extract()?);
                if entries.is_callable() {
                    let list = entries::from_function(rows, columns, entries)?;
                    entries::from_list(rows, columns, &list, ring)?
                } else {
                    entries::from_list(rows, columns, entries, ring)?
                }
            }
            _ => {
                let why = "write Matrix(rows) or Matrix(m, n, entries), with a ring before that if you like";
                return Err(PyTypeError::new_err(why));
            }
        };
        Ok(PyMatrix(Mutex::new(matrix)))
    }

    /// The ring of the entries.
    ///
    /// >>> from sorrel import Matrix
    /// >>> Matrix([[1, 2]]).ring
    /// ZZ
    #[getter]
    fn ring(&self) -> PyRing {
        PyRing(ring_in(&self.now()))
    }

    /// The numbers of rows and columns.
    ///
    /// >>> from sorrel import Matrix
    /// >>> Matrix([[1, 2, 3], [4, 5, 6]]).shape
    /// (2, 3)
    #[getter]
    fn shape(&self) -> (usize, usize) {
        each!(AnyMatrix, &*self.now(), a => (a.matrix.rows(), a.matrix.columns()))
    }
    /// The number of rows.
    #[getter]
    fn rows(&self) -> usize {
        self.shape().0
    }
    /// The number of columns.
    #[getter]
    fn cols(&self) -> usize {
        self.shape().1
    }

    /// The determinant.
    ///
    /// >>> from sorrel import Matrix, QQ
    /// >>> Matrix(QQ, [[2, 1], [1, 3]]).det()
    /// 5
    #[pyo3(signature = (**limits))]
    fn det<'py>(&self, py: Python<'py>, limits: Option<&Bound<'py, PyDict>>) -> Answer<'py> {
        let (own, options) = (self.now(), read_limits(limits)?);
        wrap(
            py,
            each!(AnyMatrix, &*own, a => {
                let determinant = |limits: &_| a.space().determinant(&a.matrix, limits);
                a.entry(match limits {
                    None => run_if_long(py, a.matrix.rows() > 3, determinant)?,
                    Some(_) => run(py, options, determinant)?,
                })
            }),
        )
    }

    /// The inverse. That of a matrix over ZZ is over QQ.
    ///
    /// >>> from sorrel import GF, Matrix
    /// >>> print(Matrix(GF(7), [[1, 2], [3, 4]]).inv())
    /// Matrix([[5, 1], [5, 3]])
    #[pyo3(signature = (**limits))]
    fn inv<'py>(&self, py: Python<'py>, limits: Option<&Bound<'py, PyDict>>) -> Answer<'py> {
        let (own, limits) = (with_fractions(self.now())?, read_limits(limits)?);
        new_matrix!(py, own, a => run(py, limits, |limits| a.space().inverse(&a.matrix, limits))?)
    }

    /// The largest number of rows of which none is a sum of multiples of the others.
    ///
    /// >>> from sorrel import Matrix
    /// >>> Matrix([[1, 2], [2, 4]]).rank()
    /// 1
    #[pyo3(signature = (**limits))]
    fn rank(&self, py: Python<'_>, limits: Option<&Bound<'_, PyDict>>) -> PyResult<usize> {
        let (own, limits) = (self.now(), read_limits(limits)?);
        each!(AnyMatrix, &*own, a => run(py, limits, |limits| a.space().rank(&a.matrix, limits)))
    }

    /// The reduced echelon form over a field, and the columns in which its rows start.
    ///
    /// >>> from sorrel import Matrix
    /// >>> form, pivots = Matrix([[1, 2, 3], [2, 4, 7]]).rref()
    /// >>> print(form, pivots)
    /// Matrix([[1, 2, 0], [0, 0, 1]]) (0, 2)
    #[pyo3(signature = (**limits))]
    fn rref<'py>(
        &self,
        py: Python<'py>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<(Bound<'py, PyAny>, Bound<'py, PyTuple>)> {
        let (own, limits) = (with_fractions(self.now())?, read_limits(limits)?);
        each!(AnyMatrix, &*own, a => {
            let Echelon { matrix, pivots } =
                run(py, limits, |limits| a.space().echelon(&a.matrix, limits))?;
            Ok((to_python(py, a.with(matrix))?, PyTuple::new(py, pivots)?))
        })
    }

    /// Columns whose multiples add up to every x with m * x = 0, and none of which can be left out.
    ///
    /// >>> from sorrel import Matrix
    /// >>> [print(x) for x in Matrix([[1, 2, 3]]).nullspace()]
    /// Matrix([[-2], [1], [0]])
    /// Matrix([[-3], [0], [1]])
    /// [None, None]
    #[pyo3(signature = (**limits))]
    fn nullspace<'py>(
        &self,
        py: Python<'py>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> PyResult<Bound<'py, PyList>> {
        let (own, limits) = (with_fractions(self.now())?, read_limits(limits)?);
        each!(AnyMatrix, &*own, a => {
            let kernel = run(py, limits, |limits| a.space().kernel(&a.matrix, limits))?;
            let column = |j| {
                let column = kernel.part(0..kernel.rows(), j..j + 1).map_err(Failure)?;
                to_python(py, a.with(column))
            };
            PyList::new(py, (0..kernel.columns()).map(column).collect::<PyResult<Vec<_>>>()?)
        })
    }

    /// The only x with m * x = b, or an error if there is none or more than one.
    ///
    /// >>> from sorrel import Matrix
    /// >>> print(Matrix([[2, 1], [1, 3]]).solve([3, 5]))
    /// Matrix([[4/5], [7/5]])
    #[pyo3(signature = (b, **limits))]
    fn solve<'py>(
        &self,
        b: &Bound<'py, PyAny>,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (py, limits) = (b.py(), read_limits(limits)?);
        let [a, b] = move_together(with_fractions(self.now())?, entries::read(b, None)?)?;
        new_matrix!(py, a, a => {
            let b = same(a, &b);
            run(py, limits, |limits| a.space().solve(&a.matrix, b, limits))?
        })
    }

    /// The characteristic polynomial, which is the determinant of x - m.
    ///
    /// >>> from sorrel import Matrix
    /// >>> Matrix([[1, 2], [3, 4]]).charpoly()
    /// x**2 - 5*x - 2
    #[pyo3(signature = (variable="x", **limits))]
    fn charpoly<'py>(
        &self,
        py: Python<'py>,
        variable: &str,
        limits: Option<&Bound<'py, PyDict>>,
    ) -> Answer<'py> {
        let (own, limits) = (self.now(), read_limits(limits)?);
        let ring = with_variable(&ring_in(&own), variable).map_err(Failure)?;
        let coefficients: Vec<Value> = each!(AnyMatrix, &*own, a => {
            let list = run(py, limits, |limits| a.space().charpoly(&a.matrix, limits))?;
            list.into_iter().map(|c| a.entry(c)).collect()
        });
        // The new variable is the first one.
        let x = each!(AnyRing, &ring, ring => {
            let x = ring.generators().swap_remove(0);
            Listed::keep(Element { ring: Arc::clone(ring), value: x })
        });
        let zero = convert(&integer(Integer::ZERO), &ring).map_err(Failure)?;
        let value = coefficients.iter().rev().try_fold(zero, |sum, c| {
            operate(py, Operation::Add, &operate(py, Operation::Multiply, &sum, &x)?, c)
        });
        wrap(py, value?)
    }

    /// The sum of the entries on the diagonal.
    ///
    /// >>> from sorrel import Matrix
    /// >>> Matrix([[1, 2], [3, 4]]).trace()
    /// 5
    fn trace<'py>(&self, py: Python<'py>) -> Answer<'py> {
        wrap(
            py,
            each!(AnyMatrix, &*self.now(), a => {
                a.entry(a.space().trace(&a.matrix).map_err(Failure)?)
            }),
        )
    }

    /// The matrix whose product with this one is the determinant on the diagonal, over any ring.
    ///
    /// >>> from sorrel import Matrix
    /// >>> print(Matrix([[1, 2], [3, 4]]).adjugate())
    /// Matrix([[4, -2], [-3, 1]])
    #[pyo3(signature = (**limits))]
    fn adjugate<'py>(&self, py: Python<'py>, limits: Option<&Bound<'py, PyDict>>) -> Answer<'py> {
        let (own, limits) = (self.now(), read_limits(limits)?);
        new_matrix!(py, own, a => run(py, limits, |limits| a.space().adjugate(&a.matrix, limits))?)
    }

    /// The matrix with rows and columns exchanged. `m.T` is the same.
    ///
    /// >>> from sorrel import Matrix
    /// >>> print(Matrix([[1, 2], [3, 4]]).T)
    /// Matrix([[1, 3], [2, 4]])
    fn transpose<'py>(&self, py: Python<'py>) -> Answer<'py> {
        new_matrix!(py, self.now(), a => a.matrix.transposed())
    }
    /// The matrix with rows and columns exchanged.
    #[getter(T)]
    fn transposed<'py>(&self, py: Python<'py>) -> Answer<'py> {
        self.transpose(py)
    }

    /// One row as a matrix.
    ///
    /// >>> from sorrel import Matrix
    /// >>> print(Matrix([[1, 2], [3, 4]]).row(1))
    /// Matrix([[3, 4]])
    fn row<'py>(&self, i: &Bound<'py, PyAny>) -> Answer<'py> {
        let (rows, _) = places(i, self.shape().0)?;
        let columns: Vec<usize> = (0..self.shape().1).collect();
        new_matrix!(i.py(), self.now(), a => a.matrix.select(&rows, &columns).map_err(Failure)?)
    }
    /// One column as a matrix.
    ///
    /// >>> from sorrel import Matrix
    /// >>> print(Matrix([[1, 2], [3, 4]]).col(1))
    /// Matrix([[2], [4]])
    fn col<'py>(&self, j: &Bound<'py, PyAny>) -> Answer<'py> {
        let (columns, _) = places(j, self.shape().1)?;
        let rows: Vec<usize> = (0..self.shape().0).collect();
        new_matrix!(j.py(), self.now(), a => a.matrix.select(&rows, &columns).map_err(Failure)?)
    }

    /// Both matrices side by side.
    ///
    /// >>> from sorrel import Matrix
    /// >>> print(Matrix([[1], [2]]).row_join(Matrix([[3], [4]])))
    /// Matrix([[1, 3], [2, 4]])
    fn row_join<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        let [a, b] = move_together(self.now(), entries::read(other, None)?)?;
        new_matrix!(other.py(), a, a => a.matrix.beside(same(a, &b)).map_err(Failure)?)
    }
    /// This matrix above the other one.
    ///
    /// >>> from sorrel import Matrix
    /// >>> print(Matrix([[1, 2]]).col_join(Matrix([[3, 4]])))
    /// Matrix([[1, 2], [3, 4]])
    fn col_join<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        let [a, b] = move_together(self.now(), entries::read(other, None)?)?;
        new_matrix!(other.py(), a, a => a.matrix.above(same(a, &b)).map_err(Failure)?)
    }

    /// The entries as a list of rows.
    ///
    /// >>> from sorrel import Matrix
    /// >>> Matrix([[1, 2], [3, 4]]).tolist()
    /// [[1, 2], [3, 4]]
    fn tolist<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyList>> {
        each!(AnyMatrix, &*self.now(), a => {
            let rows = (0..a.matrix.rows()).map(|i| wrap_all(py, a, a.matrix.row(i).iter()));
            PyList::new(py, rows.collect::<PyResult<Vec<_>>>()?)
        })
    }

    /// The matrix with a function applied to each entry.
    ///
    /// >>> from sorrel import Matrix, QQ
    /// >>> print(Matrix([[1, 2], [3, 4]]).applyfunc(lambda x: QQ(1, x)))
    /// Matrix([[1, 1/2], [1/3, 1/4]])
    fn applyfunc<'py>(&self, function: &Bound<'py, PyAny>) -> PyResult<PyMatrix> {
        let (own, py) = (self.now(), function.py());
        let entries = each!(AnyMatrix, &*own, a => wrap_all(py, a, a.matrix.entries().iter()))?;
        let entries = entries.iter().map(|x| function.call1((x,))).collect::<PyResult<Vec<_>>>()?;
        let (rows, columns) = self.shape();
        let entries = PyList::new(py, entries)?;
        let matrix = entries::from_list(rows, columns, &entries, None)?;
        Ok(PyMatrix(Mutex::new(matrix)))
    }

    /// The entries as an array of NumPy, which calls this by itself: `numpy.asarray(m)`.
    #[pyo3(signature = (dtype=None, copy=None))]
    fn __array__<'py>(
        &self,
        py: Python<'py>,
        dtype: Option<&Bound<'py, PyAny>>,
        copy: Option<bool>,
    ) -> Answer<'py> {
        if copy == Some(false) {
            return Err(PyValueError::new_err("an array of a matrix is always a copy"));
        }
        let array = arrays::write(py, &self.now())?;
        if let Some(dtype) = dtype { array.call_method1("astype", (dtype,)) } else { Ok(array) }
    }

    fn __getitem__<'py>(&self, index: &Bound<'py, PyAny>) -> Answer<'py> {
        let (py, (rows, columns, is_single)) = (index.py(), self.places(index)?);
        each!(AnyMatrix, &*self.now(), a => {
            let part = a.matrix.select(&rows, &columns).map_err(Failure)?;
            match (is_single, part.entries()) {
                (true, [entry]) => wrap(py, a.entry(entry.clone())),
                _ => to_python(py, a.with(part)),
            }
        })
    }
    fn __setitem__(&self, index: &Bound<'_, PyAny>, value: &Bound<'_, PyAny>) -> PyResult<()> {
        let (rows, columns, is_single) = self.places(index)?;
        let values = match is_single {
            true => entries::from_list(1, 1, PyList::new(value.py(), [value])?.as_any(), None)?,
            false => entries::read(value, None)?,
        };
        let shape = each!(AnyMatrix, &*values, a => (a.matrix.rows(), a.matrix.columns()));
        if shape != (rows.len(), columns.len()) {
            let why = format!("{} by {} places, but the value is", rows.len(), columns.len());
            return Err(PyValueError::new_err(format!("{why} {} by {}", shape.0, shape.1)));
        }
        self.write(&rows, &columns, values)
    }
    /// The number of entries, as in SymPy.
    fn __len__(&self) -> usize {
        self.shape().0 * self.shape().1
    }
    fn __iter__<'py>(&self, py: Python<'py>) -> PyResult<Bound<'py, PyIterator>> {
        let entries =
            each!(AnyMatrix, &*self.now(), a => wrap_all(py, a, a.matrix.entries().iter()));
        entries?.try_iter()
    }

    fn __add__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.combine(Operation::Add, other, false)
    }
    fn __radd__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.combine(Operation::Add, other, true)
    }
    fn __sub__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.combine(Operation::Subtract, other, false)
    }
    fn __rsub__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.combine(Operation::Subtract, other, true)
    }
    fn __matmul__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.combine(Operation::Multiply, other, false)
    }
    fn __rmatmul__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        self.combine(Operation::Multiply, other, true)
    }
    fn __mul__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        let product = self.scaled(other, false)?;
        product.map_or_else(|| self.combine(Operation::Multiply, other, false), Ok)
    }
    fn __rmul__<'py>(&self, other: &Bound<'py, PyAny>) -> Answer<'py> {
        let product = self.scaled(other, false)?;
        product.map_or_else(|| self.combine(Operation::Multiply, other, true), Ok)
    }
    fn __truediv__<'py>(&self, divisor: &Bound<'py, PyAny>) -> Answer<'py> {
        let py = divisor.py();
        Ok(self.scaled(divisor, true)?.unwrap_or_else(|| py.NotImplemented().into_bound(py)))
    }
    fn __neg__<'py>(&self, py: Python<'py>) -> Answer<'py> {
        new_matrix!(py, self.now(), a => a.space().negate(&a.matrix))
    }

    /// A negative power is a power of the inverse.
    fn __pow__<'py>(
        &self,
        exponent: &Bound<'py, PyAny>,
        _modulus: Option<&Bound<'py, PyAny>>,
    ) -> Answer<'py> {
        let (py, exponent) = (exponent.py(), whole_argument(exponent)?);
        let own = if exponent.is_negative() { with_fractions(self.now())? } else { self.now() };
        let Some(size) = exponent.abs().to_u64() else {
            return Err(Failure(Error::unsupported("exponents above 2**64 for a matrix")).into());
        };
        new_matrix!(py, own, a => run(py, read_limits(None)?, |limits| {
            let space = a.space();
            if exponent.is_negative() {
                return space.power(&space.inverse(&a.matrix, limits)?, size, limits);
            }
            space.power(&a.matrix, size, limits)
        })?)
    }

    fn __richcmp__<'py>(&self, other: &Bound<'py, PyAny>, sign: CompareOp) -> Answer<'py> {
        let py = other.py();
        let (CompareOp::Eq | CompareOp::Ne, Ok(other)) = (sign, other.cast::<PyMatrix>()) else {
            return Ok(py.NotImplemented().into_bound(py));
        };
        let is_equal = match move_together(self.now(), other.get().now()) {
            Ok([a, b]) => each!(AnyMatrix, &*a, a => a.matrix == *same(a, &b)),
            // Without a common ring they are different.
            Err(_) => false,
        };
        let answer = is_equal == matches!(sign, CompareOp::Eq);
        Ok(answer.into_pyobject(py)?.to_owned().into_any())
    }

    /// One line, with the ring left out.
    fn __str__(&self) -> String {
        each!(AnyMatrix, &*self.now(), a => match a.matrix.entries() {
            [] => format!("Matrix({}, {}, [])", a.matrix.rows(), a.matrix.columns()),
            _ => format!("Matrix([{}])", text_of(&a.matrix, " ", |x| a.ring.text(x))),
        })
    }

    /// Python code that makes the same matrix, with one row on each line.
    fn __repr__(&self) -> String {
        each!(AnyMatrix, &*self.now(), a => {
            let (_, kind, variables) = a.ring.parts();
            let ring = match (&kind, &variables) {
                (Kind::Integers, Variables::None) => String::new(),
                _ => a.ring.code() + ", ",
            };
            // The ring stands in front, so that a number modulo n needs nothing but the number.
            let is_residue = matches!(kind, Kind::Residues(_) | Kind::Prime(_) | Kind::OnGpu(_)) && variables == Variables::None;
            let show = |x: &_| if is_residue { a.ring.text(x) } else { a.ring.show_element(x) };
            match a.matrix.entries() {
                [] => format!("Matrix({ring}{}, {}, [])", a.matrix.rows(), a.matrix.columns()),
                _ => format!("Matrix({ring}[\n{}])", text_of(&a.matrix, "\n", show)),
            }
        })
    }
}
