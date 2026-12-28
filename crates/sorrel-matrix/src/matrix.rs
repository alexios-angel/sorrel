//! A matrix as plain data.

use sorrel_base::{Error, Result};
use std::ops::Range;

/// A matrix: its entries row by row. Like every element, it doesn't know its ring.
///
/// ```
/// use sorrel_matrix::Matrix;
/// let a = Matrix::from_rows(vec![vec![1, 2, 3], vec![4, 5, 6]]).unwrap();
/// assert_eq!((a.rows(), a.columns()), (2, 3));
/// assert_eq!(a.get(1, 0), Some(&4));
/// assert_eq!(a.transposed().entries(), [1, 4, 2, 5, 3, 6]);
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Matrix<E> {
    rows: usize,
    columns: usize,
    entries: Vec<E>,
}

impl<E> Matrix<E> {
    /// A matrix with these entries, row by row.
    pub fn new(rows: usize, columns: usize, entries: Vec<E>) -> Result<Matrix<E>> {
        if rows.checked_mul(columns) != Some(entries.len()) {
            let count = entries.len();
            let why = format!("{count} entries don't fill {rows} rows and {columns} columns");
            return Err(Error::invalid(why));
        }
        Ok(Matrix { rows, columns, entries })
    }

    /// A matrix with these rows, which have to be equally long.
    pub fn from_rows(rows: Vec<Vec<E>>) -> Result<Matrix<E>> {
        let columns = rows.first().map_or(0, Vec::len);
        if rows.iter().any(|row| row.len() != columns) {
            return Err(Error::invalid("the rows of a matrix have to be equally long"));
        }
        Ok(Matrix { rows: rows.len(), columns, entries: rows.into_iter().flatten().collect() })
    }

    /// How many rows there are.
    #[inline]
    #[must_use]
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// How many columns there are.
    #[inline]
    #[must_use]
    pub fn columns(&self) -> usize {
        self.columns
    }

    /// Whether there are as many rows as columns.
    #[inline]
    #[must_use]
    pub fn is_square(&self) -> bool {
        self.rows == self.columns
    }

    /// The entries row by row.
    #[inline]
    #[must_use]
    pub fn entries(&self) -> &[E] {
        &self.entries
    }

    /// The entries row by row, to change them in place.
    ///
    /// ```
    /// use sorrel_matrix::Matrix;
    /// let mut a = Matrix::new(1, 2, vec![1, 2]).unwrap();
    /// a.entries_mut()[1] = 5;
    /// assert_eq!(a.get(0, 1), Some(&5));
    /// ```
    #[must_use]
    pub fn entries_mut(&mut self) -> &mut [E] {
        &mut self.entries
    }

    /// The entries row by row, and nothing else is kept.
    #[must_use]
    pub fn into_entries(self) -> Vec<E> {
        self.entries
    }

    /// The entry in a row and a column, which are counted from 0.
    #[inline]
    #[must_use]
    pub fn get(&self, row: usize, column: usize) -> Option<&E> {
        if column < self.columns { self.entries.get(row * self.columns + column) } else { None }
    }

    /// The entries of one row, or none if there is no such row.
    #[inline]
    #[must_use]
    pub fn row(&self, row: usize) -> &[E] {
        self.entries.get(row * self.columns..(row + 1) * self.columns).unwrap_or(&[])
    }

    /// The matrix with a function applied to each entry.
    ///
    /// ```
    /// use sorrel_matrix::Matrix;
    /// let a = Matrix::new(1, 2, vec![3, 4]).unwrap();
    /// assert_eq!(a.map(|x| x * x).entries(), [9, 16]);
    /// ```
    pub fn map<F>(&self, function: impl FnMut(&E) -> F) -> Matrix<F> {
        let entries = self.entries.iter().map(function).collect();
        Matrix { rows: self.rows, columns: self.columns, entries }
    }

    /// The same for a function that can fail.
    pub fn try_map<F>(&self, function: impl FnMut(&E) -> Result<F>) -> Result<Matrix<F>> {
        let entries = self.entries.iter().map(function).collect::<Result<_>>()?;
        Ok(Matrix { rows: self.rows, columns: self.columns, entries })
    }
}

impl<E: Clone> Matrix<E> {
    /// The rows as columns.
    #[must_use]
    pub fn transposed(&self) -> Matrix<E> {
        let entries = sorrel_ring::lists::transposed(self.columns, &self.entries);
        Matrix { rows: self.columns, columns: self.rows, entries }
    }

    /// The entries in some rows and some columns.
    ///
    /// ```
    /// use sorrel_matrix::Matrix;
    /// let a = Matrix::new(2, 3, vec![1, 2, 3, 4, 5, 6]).unwrap();
    /// assert_eq!(a.part(1..2, 0..2).unwrap().entries(), [4, 5]);
    /// assert!(a.part(1..3, 0..2).is_err());
    /// ```
    pub fn part(&self, rows: Range<usize>, columns: Range<usize>) -> Result<Matrix<E>> {
        self.select(&rows.collect::<Vec<_>>(), &columns.collect::<Vec<_>>())
    }

    /// The entries in some rows and some columns, in the given order.
    pub fn select(&self, rows: &[usize], columns: &[usize]) -> Result<Matrix<E>> {
        if rows.iter().any(|&i| i >= self.rows) || columns.iter().any(|&j| j >= self.columns) {
            return Err(Error::invalid("the matrix has no such row or column"));
        }
        let entry =
            |i: usize| columns.iter().map(move |j| self.entries[i * self.columns + j].clone());
        let entries = rows.iter().flat_map(|&i| entry(i)).collect();
        Ok(Matrix { rows: rows.len(), columns: columns.len(), entries })
    }

    /// The rows of both matrices, those of `other` to the right.
    ///
    /// ```
    /// use sorrel_matrix::Matrix;
    /// let a = Matrix::new(2, 1, vec![1, 2]).unwrap();
    /// assert_eq!(a.beside(&a).unwrap().entries(), [1, 1, 2, 2]);
    /// ```
    pub fn beside(&self, other: &Matrix<E>) -> Result<Matrix<E>> {
        if self.rows != other.rows {
            return Err(Error::invalid("matrices side by side need the same number of rows"));
        }
        let row = |i: usize| self.row(i).iter().chain(other.row(i)).cloned();
        let entries = (0..self.rows).flat_map(row).collect();
        Ok(Matrix { rows: self.rows, columns: self.columns + other.columns, entries })
    }

    /// The rows of this matrix, and then those of `other`.
    pub fn above(&self, other: &Matrix<E>) -> Result<Matrix<E>> {
        if self.columns != other.columns {
            return Err(Error::invalid("matrices on top of each other need equally long rows"));
        }
        let entries = self.entries.iter().chain(&other.entries).cloned().collect();
        Ok(Matrix { rows: self.rows + other.rows, columns: self.columns, entries })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shapes_that_dont_fit() {
        assert!(Matrix::new(2, 2, vec![1; 3]).is_err());
        assert!(Matrix::<u8>::new(usize::MAX, 2, Vec::new()).is_err());
        assert!(Matrix::from_rows(vec![vec![1], vec![1, 2]]).is_err());
        let (a, b) =
            (Matrix::new(1, 2, vec![1, 2]).unwrap(), Matrix::new(2, 1, vec![1, 2]).unwrap());
        assert!(a.beside(&b).is_err() && a.above(&b).is_err());
    }

    #[test]
    fn no_rows_or_no_columns() {
        let a = Matrix::<u8>::new(3, 0, Vec::new()).unwrap();
        assert_eq!((a.transposed().rows(), a.transposed().columns()), (0, 3));
        assert_eq!((a.get(0, 0), a.row(2)), (None, &[][..]));
        assert_eq!(a.above(&a).unwrap().rows(), 6);
        assert_eq!(a.beside(&Matrix::new(3, 1, vec![1, 2, 3]).unwrap()).unwrap().row(1), [2]);
    }

    #[test]
    fn places_outside() {
        let a = Matrix::new(2, 2, vec![1, 2, 3, 4]).unwrap();
        assert_eq!((a.get(0, 2), a.get(2, 0), a.row(2)), (None, None, &[][..]));
        assert_eq!(a.select(&[1, 0, 1], &[1]).unwrap().entries(), [4, 2, 4]);
    }
}
