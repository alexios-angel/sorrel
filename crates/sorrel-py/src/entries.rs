//! How a matrix comes from Python, and how it gets from one ring to another.

use crate::arrays;
use crate::convert::{Convert, common, convert_matrix, is_same, with_quotients};
use crate::element::{PyElement, with_value};
use crate::errors::Failure;
use crate::matrix::PyMatrix;
use crate::operators::ring_of;
use crate::ring::elements;
use crate::rings::{AnyMatrix, AnyRing, Listed, MatrixOver, Value, each};
use pyo3::exceptions::{PyIndexError, PyTypeError};
use pyo3::prelude::*;
use pyo3::types::{PyList, PySlice};
use sorrel_matrix::Matrix;
use sorrel_ring::ZZ;
use std::sync::Arc;

/// The ring of the entries.
pub fn ring_in(matrix: &AnyMatrix) -> AnyRing {
    each!(AnyMatrix, matrix, a => Listed::any(Arc::clone(&a.ring)))
}

/// The matrix over another ring, or the same one if it is over that ring already.
pub fn move_to(matrix: Arc<AnyMatrix>, ring: &AnyRing) -> PyResult<Arc<AnyMatrix>> {
    if is_same(&ring_in(&matrix), ring) {
        return Ok(matrix);
    }
    Ok(Arc::new(convert_matrix(&matrix, ring).map_err(Failure)?))
}

/// The matrix over a ring that has quotients: fractions in place of integers.
pub fn with_fractions(matrix: Arc<AnyMatrix>) -> PyResult<Arc<AnyMatrix>> {
    let ring = with_quotients(&ring_in(&matrix)).map_err(Failure)?;
    move_to(matrix, &ring)
}

/// Both matrices over the smallest ring that both get to by themselves.
pub fn move_together(a: Arc<AnyMatrix>, b: Arc<AnyMatrix>) -> PyResult<[Arc<AnyMatrix>; 2]> {
    let ring = common(&ring_in(&a), &ring_in(&b)).map_err(Failure)?;
    Ok([move_to(a, &ring)?, move_to(b, &ring)?])
}

/// The second matrix, which was moved to the ring of the first one before.
pub fn same<'a, R: Listed>(_: &MatrixOver<R>, other: &'a AnyMatrix) -> &'a Matrix<R::Element> {
    &R::find_matrix(other).unwrap_or_else(|| unreachable!("a matrix over another ring")).matrix
}

/// A matrix from one of ours, an array of NumPy, or a list of rows. A plain list of numbers is a column,
/// as in SymPy.
pub fn read(object: &Bound<'_, PyAny>, ring: Option<&AnyRing>) -> PyResult<Arc<AnyMatrix>> {
    if let Ok(matrix) = object.cast::<PyMatrix>() {
        let matrix = matrix.get().now();
        return if let Some(ring) = ring { move_to(matrix, ring) } else { Ok(matrix) };
    }
    if object.hasattr("ndim")? {
        return arrays::read(object, ring);
    }
    let rows: Vec<Bound<'_, PyAny>> = object.try_iter()?.collect::<PyResult<_>>()?;
    if !rows.first().map_or(Ok(true), is_row)? {
        return from_list(rows.len(), 1, object, ring);
    }
    let Some(ring) = ring else {
        let entries = rows.iter().map(values).collect::<PyResult<Vec<_>>>()?;
        return over_smallest_ring(&Matrix::from_rows(entries).map_err(Failure)?);
    };
    each!(AnyRing, ring, ring => {
        let entries = rows.iter().map(|row| elements(&**ring, row)).collect::<PyResult<Vec<_>>>()?;
        let matrix = Matrix::from_rows(entries).map_err(Failure)?;
        Ok(Arc::new(Listed::keep_matrix(MatrixOver { ring: Arc::clone(ring), matrix })))
    })
}

fn is_row(row: &Bound<'_, PyAny>) -> PyResult<bool> {
    Ok(row.hasattr("__iter__")? && row.cast::<PyElement>().is_err())
}

/// The values in a list of numbers.
fn values(list: &Bound<'_, PyAny>) -> PyResult<Vec<Value>> {
    let read = |object: Bound<'_, PyAny>| {
        let value = with_value(&object, |value| Ok(value.clone()))?;
        value.ok_or_else(|| PyTypeError::new_err(format!("{object} is not a number")))
    };
    list.try_iter()?.map(|object| read(object?)).collect()
}

/// A matrix with this many rows and columns from the list of all its entries, row by row.
pub fn from_list(
    rows: usize,
    columns: usize,
    list: &Bound<'_, PyAny>,
    ring: Option<&AnyRing>,
) -> PyResult<Arc<AnyMatrix>> {
    let Some(ring) = ring else {
        return over_smallest_ring(&Matrix::new(rows, columns, values(list)?).map_err(Failure)?);
    };
    each!(AnyRing, ring, ring => {
        let matrix = Matrix::new(rows, columns, elements(&**ring, list)?).map_err(Failure)?;
        Ok(Arc::new(Listed::keep_matrix(MatrixOver { ring: Arc::clone(ring), matrix })))
    })
}

fn over_smallest_ring(matrix: &Matrix<Value>) -> PyResult<Arc<AnyMatrix>> {
    let mut ring = Listed::any(Arc::new(ZZ));
    for value in matrix.entries() {
        let own = ring_of(value);
        if !is_same(&ring, &own) {
            ring = common(&ring, &own).map_err(Failure)?;
        }
    }
    each!(AnyRing, &ring, ring => {
        let matrix = matrix.try_map(|value| ring.take(value)).map_err(Failure)?;
        Ok(Arc::new(Listed::keep_matrix(MatrixOver { ring: Arc::clone(ring), matrix })))
    })
}

/// The entries that a function gives for each row and column.
pub fn from_function<'py>(
    rows: usize,
    columns: usize,
    function: &Bound<'py, PyAny>,
) -> PyResult<Bound<'py, PyList>> {
    let places = (0..rows).flat_map(|i| (0..columns).map(move |j| (i, j)));
    let entries = places.map(|place| function.call1(place)).collect::<PyResult<Vec<_>>>()?;
    PyList::new(function.py(), entries)
}

/// The places that an index means, and whether it is a single one. It is a number, which may count from
/// the end, or a slice.
pub fn places(index: &Bound<'_, PyAny>, size: usize) -> PyResult<(Vec<usize>, bool)> {
    if let Ok(slice) = index.cast::<PySlice>() {
        let slice = slice.indices(size.try_into()?)?;
        let place = |i: usize| (slice.start + i as isize * slice.step) as usize;
        return Ok(((0..slice.slicelength).map(place).collect(), false));
    }
    let place: isize = index.extract()?;
    let from_start = if place < 0 { place + size as isize } else { place };
    match usize::try_from(from_start).ok().filter(|&place| place < size) {
        Some(place) => Ok((vec![place], true)),
        None => Err(PyIndexError::new_err(format!("{place} is outside of a matrix with {size}"))),
    }
}
