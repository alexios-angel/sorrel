//! Gaussian elimination over a field in which every element takes the same room.
//!
//! The columns are halved again and again, so that nearly all of the work is in products of matrices
//! (Jeannerod, Pernet and Storjohann, "Rank-profile revealing Gaussian elimination and the CUP matrix
//! decomposition", Journal of Symbolic Computation 56, 2013).

use crate::entries::{Echelon, no_inverse};
use crate::matrices::others;
use crate::{Matrices, Matrix};
use sorrel_base::{Error, Limits, Result};
use sorrel_ring::Field;
use std::ops::Range;

/// So many columns or rows are done one by one.
const FEW: usize = 8;

/// A matrix on its way to echelon form.
///
/// The pivot number i ends up in row i. Below it there would be zeros, but their places are used: each
/// keeps the factor with which the row of the pivot was added to make that zero.
pub(crate) struct Elimination<'a, F: Field> {
    field: &'a F,
    limits: &'a Limits,
    columns: usize,
    entries: Vec<F::Element>,
    /// The column of each pivot.
    pivots: Vec<usize>,
    /// 1 / pivot for each pivot.
    inverses: Vec<F::Element>,
    /// Which row of the original matrix each row is.
    order: Vec<usize>,
    /// Whether two rows changed places an odd number of times.
    is_odd: bool,
}

impl<'a, F: Field> Elimination<'a, F> {
    pub(crate) fn new(field: &'a F, a: Matrix<F::Element>, limits: &'a Limits) -> Self {
        let order = (0..a.rows()).collect();
        let columns = a.columns();
        let (pivots, inverses) = (Vec::new(), Vec::new());
        let entries = a.into_entries();
        Elimination { field, limits, columns, entries, pivots, inverses, order, is_odd: false }
    }

    /// The column of each pivot that was found so far.
    pub(crate) fn pivots(&self) -> &[usize] {
        &self.pivots
    }

    /// The original rows that have a pivot now.
    pub(crate) fn pivot_rows(&self) -> &[usize] {
        &self.order[..self.pivots.len()]
    }

    /// The determinant of the first `size` columns, once they are done, if there are as many rows.
    fn determinant(&self, size: usize) -> F::Element {
        if self.pivots.len() < size {
            return self.field.zero();
        }
        let pivots = self.entries.iter().step_by(self.columns + 1).take(size);
        let product = pivots.fold(self.field.one(), |product, x| self.field.mul(&product, x));
        if self.is_odd { self.field.negate(&product) } else { product }
    }

    /// Copies the entries in some rows and columns.
    fn copy(&self, rows: Range<usize>, columns: &[usize]) -> Vec<F::Element> {
        let entry = |i: usize| columns.iter().map(move |j| &self.entries[i * self.columns + j]);
        rows.flat_map(entry).cloned().collect()
    }

    /// Finds the pivots in some columns. Nothing else changes, except for the order of the rows.
    pub(crate) fn reduce(&mut self, columns: Range<usize>) -> Result<()> {
        if columns.len() <= FEW {
            return columns.clone().try_for_each(|j| self.reduce_one(j..columns.end));
        }
        let middle = columns.start + columns.len() / 2;
        let first = self.pivots.len();
        self.reduce(columns.start..middle)?;
        self.follow(first..self.pivots.len(), middle..columns.end)?;
        self.reduce(middle..columns.end)
    }

    /// Makes zeros in the first of some columns, below the next pivot.
    fn reduce_one(&mut self, columns: Range<usize>) -> Result<()> {
        self.limits.check()?;
        let top = self.pivots.len();
        if !self.raise_pivot(columns.start) {
            return Ok(());
        }
        let (upper, lower) = self.entries.split_at_mut((top + 1) * self.columns);
        let pivot = &upper[top * self.columns..][columns.clone()];
        let inverse = self.field.inverse(&pivot[0])?;
        let minus = self.field.negate(&inverse);
        for row in lower.chunks_exact_mut(self.columns) {
            let (factor, row) = row[columns.clone()].split_at_mut(1);
            factor[0] = self.field.mul(&factor[0], &minus);
            self.field.add_multiple(row, &factor[0], &pivot[1..]);
        }
        self.pivots.push(columns.start);
        self.inverses.push(inverse);
        Ok(())
    }

    /// Moves a row with an entry in this column up to where the next pivot belongs, if there is one.
    fn raise_pivot(&mut self, column: usize) -> bool {
        let top = self.pivots.len();
        let mut rows = self.entries.chunks_exact(self.columns).skip(top);
        let Some(below) = rows.position(|row| !self.field.is_zero(&row[column])) else {
            return false;
        };
        if below > 0 {
            let (upper, lower) = self.entries.split_at_mut((top + below) * self.columns);
            upper[top * self.columns..][..self.columns].swap_with_slice(&mut lower[..self.columns]);
            self.order.swap(top, top + below);
            self.is_odd = !self.is_odd;
        }
        true
    }

    /// Does to other columns what was done to find some of the pivots.
    pub(crate) fn follow(&mut self, pivots: Range<usize>, columns: Range<usize>) -> Result<()> {
        self.follow_in_pivot_rows(pivots.clone(), columns.clone())?;
        self.add_rows(pivots.end..self.order.len(), pivots, columns)
    }

    /// The same in the rows of these pivots alone. Each gets multiples of the ones above it.
    fn follow_in_pivot_rows(&mut self, pivots: Range<usize>, columns: Range<usize>) -> Result<()> {
        if pivots.len() <= FEW {
            for row in pivots.clone() {
                (pivots.start..row).for_each(|above| self.add_row(above, row, columns.clone()));
            }
            return Ok(());
        }
        let middle = pivots.start + pivots.len() / 2;
        self.follow_in_pivot_rows(pivots.start..middle, columns.clone())?;
        self.add_rows(middle..pivots.end, pivots.start..middle, columns.clone())?;
        self.follow_in_pivot_rows(middle..pivots.end, columns)
    }

    /// Adds a multiple of the row of a pivot to a row below it.
    fn add_row(&mut self, above: usize, row: usize, columns: Range<usize>) {
        let factor = self.entries[row * self.columns + self.pivots[above]].clone();
        let (upper, lower) = self.entries.split_at_mut(row * self.columns);
        let above = &upper[above * self.columns..][columns.clone()];
        self.field.add_multiple(&mut lower[columns], &factor, above);
    }

    /// Adds multiples of the rows of some pivots to rows below them.
    fn add_rows(
        &mut self,
        rows: Range<usize>,
        pivots: Range<usize>,
        columns: Range<usize>,
    ) -> Result<()> {
        if rows.is_empty() || pivots.is_empty() || columns.is_empty() {
            return Ok(());
        }
        let shape = [rows.len(), pivots.len(), columns.len()];
        let factors = self.copy(rows.clone(), &self.pivots[pivots.clone()]);
        let above = self.copy(pivots, &columns.clone().collect::<Vec<_>>());
        let product = self.field.mul_matrices(shape, &factors, &above, self.limits)?;
        for (row, product) in rows.zip(product.chunks_exact(columns.len())) {
            let row = &mut self.entries[row * self.columns..][columns.clone()];
            row.iter_mut().zip(product).for_each(|(x, y)| self.field.add_to(x, y));
        }
        Ok(())
    }

    /// Solves the equations that belong to some pivots, from the last one up. `right` has `width` columns
    /// with the right sides, which become the solutions.
    fn solve_upwards(
        &self,
        pivots: Range<usize>,
        right: &mut [F::Element],
        width: usize,
    ) -> Result<()> {
        if pivots.len() <= FEW {
            pivots.clone().rev().for_each(|row| self.solve_one(row, &pivots, right, width));
            return Ok(());
        }
        let middle = pivots.start + pivots.len() / 2;
        let (upper, lower) = right.split_at_mut((middle - pivots.start) * width);
        self.solve_upwards(middle..pivots.end, lower, width)?;
        let factors = self.copy(pivots.start..middle, &self.pivots[middle..pivots.end]);
        let shape = [middle - pivots.start, pivots.end - middle, width];
        let known = self.field.mul_matrices(shape, &factors, lower, self.limits)?;
        upper.iter_mut().zip(&known).for_each(|(x, y)| *x = self.field.sub(x, y));
        self.solve_upwards(pivots.start..middle, upper, width)
    }

    /// Solves one equation, when the ones below it are solved.
    fn solve_one(&self, row: usize, pivots: &Range<usize>, right: &mut [F::Element], width: usize) {
        let (upper, lower) = right.split_at_mut((row + 1 - pivots.start) * width);
        let solution = &mut upper[(row - pivots.start) * width..];
        for (below, known) in (row + 1..pivots.end).zip(lower.chunks_exact(width)) {
            let factor = &self.entries[row * self.columns + self.pivots[below]];
            self.field.add_multiple(solution, &self.field.negate(factor), known);
        }
        self.field.scale(solution, &self.inverses[row]);
    }

    /// Some columns in the rows with a pivot, after the matrix of the pivots has become the identity.
    fn solutions(&self, columns: &[usize]) -> Result<Vec<F::Element>> {
        let mut right = self.copy(0..self.pivots.len(), columns);
        if !columns.is_empty() {
            self.solve_upwards(0..self.pivots.len(), &mut right, columns.len())?;
        }
        Ok(right)
    }
}

/// The determinant of a square matrix.
pub fn determinant<F: Field>(
    field: &F,
    a: Matrix<F::Element>,
    limits: &Limits,
) -> Result<F::Element> {
    let size = a.columns();
    let mut elimination = Elimination::new(field, a, limits);
    elimination.reduce(0..size)?;
    Ok(elimination.determinant(size))
}

/// The reduced echelon form.
pub fn echelon<F: Field>(
    field: &F,
    a: &Matrix<F::Element>,
    limits: &Limits,
) -> Result<Echelon<F::Element>> {
    let mut elimination = Elimination::new(field, a.clone(), limits);
    elimination.reduce(0..a.columns())?;
    let free: Vec<usize> = others(a.columns(), &elimination.pivots).collect();
    let solutions = elimination.solutions(&free)?;
    let mut entries = Matrices::new(field.clone()).zero(a.rows(), a.columns())?.into_entries();
    for (row, pivot) in elimination.pivots.iter().enumerate() {
        let out = &mut entries[row * a.columns()..];
        out[*pivot] = field.one();
        let solution = &solutions[row * free.len()..];
        free.iter().zip(solution).for_each(|(&column, x)| out[column] = x.clone());
    }
    let matrix = Matrix::new(a.rows(), a.columns(), entries)?;
    Ok(Echelon { matrix, pivots: elimination.pivots })
}

/// The errors for equations without exactly one solution.
pub(crate) fn no_solution() -> Error {
    Error::NotInvertible("these equations have no solution".into())
}

pub(crate) fn many_solutions() -> Error {
    Error::NotInvertible("these equations have more than one solution".into())
}

/// The only x with a * x = b.
pub fn solve<F: Field>(
    field: &F,
    a: &Matrix<F::Element>,
    b: &Matrix<F::Element>,
    limits: &Limits,
) -> Result<Matrix<F::Element>> {
    let (size, width) = (a.columns(), a.columns() + b.columns());
    let mut elimination = Elimination::new(field, a.beside(b)?, limits);
    elimination.reduce(0..size)?;
    let found = elimination.pivots.len();
    elimination.follow(0..found, size..width)?;
    let right: Vec<usize> = (size..width).collect();
    if !elimination.copy(found..a.rows(), &right).iter().all(|x| field.is_zero(x)) {
        return Err(no_solution());
    }
    if found < size {
        return Err(many_solutions());
    }
    Matrix::new(size, b.columns(), elimination.solutions(&right)?)
}

/// The inverse of a square matrix.
pub fn inverse<F: Field>(
    field: &F,
    a: &Matrix<F::Element>,
    limits: &Limits,
) -> Result<Matrix<F::Element>> {
    let identity = Matrices::new(field.clone()).identity(a.rows())?;
    solve(field, a, &identity, limits).map_err(no_inverse)
}

/// The number of independent rows.
pub fn rank<F: Field>(field: &F, a: &Matrix<F::Element>, limits: &Limits) -> Result<usize> {
    let mut elimination = Elimination::new(field, a.clone(), limits);
    elimination.reduce(0..a.columns())?;
    Ok(elimination.pivots.len())
}

/// The inverse of a matrix, and its determinant.
type Inverse<E> = (Matrix<E>, E);

/// Both, or nothing if there is no inverse.
pub(crate) fn inverse_and_determinant<F: Field>(
    field: &F,
    a: &Matrix<F::Element>,
    limits: &Limits,
) -> Result<Option<Inverse<F::Element>>> {
    let size = a.columns();
    let identity = Matrices::new(field.clone()).identity(size)?;
    let mut elimination = Elimination::new(field, a.beside(&identity)?, limits);
    elimination.reduce(0..size)?;
    if elimination.pivots.len() < size {
        return Ok(None);
    }
    elimination.follow(0..size, size..2 * size)?;
    let inverse = elimination.solutions(&(size..2 * size).collect::<Vec<_>>())?;
    Ok(Some((Matrix::new(size, size, inverse)?, elimination.determinant(size))))
}

/// The characteristic polynomial from the constant coefficient on (Cohen, "A Course in Computational
/// Algebraic Number Theory", algorithm 2.2.9).
pub fn charpoly<F: Field>(
    field: &F,
    a: &Matrix<F::Element>,
    limits: &Limits,
) -> Result<Vec<F::Element>> {
    let size = a.rows();
    let mut entries = a.clone().into_entries();
    for column in 0..size.saturating_sub(2) {
        limits.check()?;
        hessenberg_step(field, &mut entries, size, column)?;
    }
    // The polynomial of the first k rows and columns, for each k.
    let mut polys = vec![vec![field.one()]];
    for _ in 0..size {
        limits.check()?;
        polys.push(next_charpoly(field, &entries, size, &polys));
    }
    Ok(polys.pop().unwrap_or_default())
}

/// The characteristic polynomial of one more row and column, from all the ones before it. The matrix has
/// nothing but zeros more than one place below the diagonal.
fn next_charpoly<F: Field>(
    field: &F,
    entries: &[F::Element],
    size: usize,
    polys: &[Vec<F::Element>],
) -> Vec<F::Element> {
    let k = polys.len() - 1;
    let mut next = vec![field.zero()];
    next.extend_from_slice(&polys[k]);
    // The product of the entries just below the diagonal, from row i + 1 to row k.
    let mut product = field.one();
    for i in (0..=k).rev() {
        let factor = field.negate(&field.mul(&product, &entries[i * size + k]));
        field.add_multiple(&mut next, &factor, &polys[i]);
        if i > 0 {
            product = field.mul(&product, &entries[i * size + i - 1]);
        }
    }
    next
}

/// Makes zeros in a column, more than one place below the diagonal, without a change of the
/// characteristic polynomial: what is done to the rows is undone in the columns.
fn hessenberg_step<F: Field>(
    field: &F,
    entries: &mut [F::Element],
    size: usize,
    column: usize,
) -> Result<()> {
    let top = column + 1;
    let Some(row) = (top..size).find(|i| !field.is_zero(&entries[i * size + column])) else {
        return Ok(());
    };
    if row > top {
        let (upper, lower) = entries.split_at_mut(row * size);
        upper[top * size..][..size].swap_with_slice(&mut lower[..size]);
        entries.chunks_exact_mut(size).for_each(|line| line.swap(top, row));
    }
    let (upper, lower) = entries.split_at_mut((top + 1) * size);
    let pivot = &upper[top * size + column..];
    let inverse = field.inverse(&pivot[0])?;
    let mut factors = Vec::with_capacity(size - top - 1);
    for line in lower.chunks_exact_mut(size) {
        let factor = field.mul(&line[column], &inverse);
        field.add_multiple(&mut line[column..], &field.negate(&factor), pivot);
        factors.push(factor);
    }
    for line in entries.chunks_exact_mut(size) {
        let sum = field.dot(&factors, &line[top + 1..]);
        field.add_to(&mut line[top], &sum);
    }
    Ok(())
}
