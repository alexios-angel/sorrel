//! Matrices from arrays of NumPy, and back.

use crate::convert::{Convert, Plain};
use crate::element::{Answer, wrap};
use crate::entries::from_list;
use crate::errors::Failure;
use crate::numbers::write_integer;
use crate::rings::{AnyMatrix, AnyRing, Listed, MatrixOver, each};
use pyo3::buffer::{Element, PyBuffer};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use sorrel_int::Integer;
use sorrel_matrix::Matrix;
use sorrel_ring::{Ring, ZZ};
use std::sync::Arc;

/// A matrix from an array with two dimensions, or a column from one with a single dimension. Without a
/// ring, whole numbers go to ZZ.
pub fn read(array: &Bound<'_, PyAny>, ring: Option<&AnyRing>) -> PyResult<Arc<AnyMatrix>> {
    let shape: Vec<usize> = array.getattr("shape")?.extract()?;
    let (rows, columns) = match shape[..] {
        [rows, columns] => (rows, columns),
        [rows] => (rows, 1),
        _ => {
            let why = format!("an array with {} dimensions is not a matrix", shape.len());
            return Err(PyValueError::new_err(why));
        }
    };
    let kind: String = array.getattr("dtype")?.getattr("kind")?.extract()?;
    let integers = Listed::any(Arc::new(ZZ));
    let whole_ring = ring.unwrap_or(&integers);
    match kind.as_str() {
        "i" | "b" => of_whole(rows, columns, &numbers::<i64>(array, "int64")?, whole_ring),
        "u" => of_whole(rows, columns, &numbers::<u64>(array, "uint64")?, whole_ring),
        "O" => {
            let list = array.call_method0("ravel")?.call_method0("tolist")?;
            from_list(rows, columns, &list, ring)
        }
        _ => {
            let name = array.getattr("dtype")?;
            let why = format!(
                "an array of type {name} doesn't hold exact numbers. Convert it first, for example with \
                 array.astype(int), or use fractions such as QQ(1, 2)"
            );
            Err(PyTypeError::new_err(why))
        }
    }
}

/// The numbers in an array, row by row.
fn numbers<T: Element>(array: &Bound<'_, PyAny>, name: &str) -> PyResult<Vec<T>> {
    PyBuffer::<T>::get(&array.call_method1("astype", (name,))?)?.to_vec(array.py())
}

fn of_whole<T: Copy + Into<Integer>>(
    rows: usize,
    columns: usize,
    numbers: &[T],
    ring: &AnyRing,
) -> PyResult<Arc<AnyMatrix>> {
    each!(AnyRing, ring, ring => {
        let entries = numbers.iter().map(|&x| ring.integer(&x.into())).collect();
        let matrix = Matrix::new(rows, columns, entries).map_err(Failure)?;
        Ok(Arc::new(Listed::keep_matrix(MatrixOver { ring: Arc::clone(ring), matrix })))
    })
}

/// An array with the entries. It has the type int64 if they are whole numbers that all fit, and holds
/// Python's `int` or our own elements if not.
pub fn write<'py>(py: Python<'py>, matrix: &AnyMatrix) -> Answer<'py> {
    let small: Option<Vec<i64>> = match matrix {
        AnyMatrix::Integers(a) => a.matrix.entries().iter().map(Integer::to_i64).collect(),
        AnyMatrix::ResiduesModN(a) => signed(a.matrix.entries()),
        AnyMatrix::PrimeField(a) => signed(a.matrix.entries()),
        AnyMatrix::OnGpu(a) => signed(a.matrix.entries()),
        _ => None,
    };
    let shape = each!(AnyMatrix, matrix, a => (a.matrix.rows(), a.matrix.columns()));
    let empty = |name: &str| py.import("numpy")?.call_method1("empty", (shape, name));
    if let Some(small) = small {
        let array = empty("int64")?;
        if !small.is_empty() {
            PyBuffer::<i64>::get(&array)?.copy_from_slice(py, &small)?;
        }
        return Ok(array);
    }
    let array = empty("object")?;
    each!(AnyMatrix, matrix, a => {
        for (place, x) in a.matrix.entries().iter().enumerate() {
            let object = match a.ring.number(x) {
                Ok(Plain::Integer(n) | Plain::Residue(n, _)) => write_integer(py, &n)?,
                _ => wrap(py, a.entry(x.clone()))?,
            };
            array.set_item((place / shape.1, place % shape.1), object)?;
        }
    });
    Ok(array)
}

fn signed(entries: &[u64]) -> Option<Vec<i64>> {
    entries.iter().map(|&x| i64::try_from(x).ok()).collect()
}
