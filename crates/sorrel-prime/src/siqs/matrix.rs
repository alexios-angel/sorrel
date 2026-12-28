//! The dependencies among the relations, over the field of two elements.
//!
//! A row stands for a prime of the base, and the last one for the sign; a column stands for a
//! relation, and its bit says whether the prime divides A g(x) an odd number of times. A vector of
//! the null space picks relations whose product is a square. Gauss's elimination is enough here:
//! for sixty digits it takes a fraction of a second, where the sieving takes seconds.

use sorrel_base::{Limits, Result, Room};

/// Rows of bits, one bit for each relation.
pub(super) struct Matrix {
    words: usize,
    bits: Vec<u64>,
    rows: usize,
    columns: usize,
    _room: Room,
}

impl Matrix {
    /// A matrix of zeros.
    pub(super) fn new(rows: usize, columns: usize, limits: &Limits) -> Result<Matrix> {
        let words = columns.div_ceil(64);
        let size = rows.saturating_mul(words);
        let room = limits.room(size.saturating_mul(8))?;
        Ok(Matrix { words, bits: vec![0; size], rows, columns, _room: room })
    }

    /// Turns the bit of a prime and a relation on.
    pub(super) fn set(&mut self, row: usize, column: usize) {
        self.bits[row * self.words + column / 64] ^= 1 << (column % 64);
    }

    fn bit(&self, row: usize, column: usize) -> bool {
        self.bits[row * self.words + column / 64] >> (column % 64) & 1 == 1
    }

    /// Adds row `from` to row `to`, which are different.
    fn add_row(&mut self, to: usize, from: usize) {
        let (first, second) = self.bits.split_at_mut(to.max(from) * self.words);
        let (to, from) = match to < from {
            true => (&mut first[to * self.words..][..self.words], &second[..self.words]),
            false => (&mut second[..self.words], &first[from * self.words..][..self.words]),
        };
        to.iter_mut().zip(from).for_each(|(to, from)| *to ^= from);
    }

    fn swap_rows(&mut self, a: usize, b: usize) {
        for word in 0..self.words {
            self.bits.swap(a * self.words + word, b * self.words + word);
        }
    }

    /// Adds the pivot row to every other row that has a one in this column.
    fn eliminate(&mut self, pivot: usize, column: usize) {
        for row in 0..self.rows {
            if row != pivot && self.bit(row, column) {
                self.add_row(row, pivot);
            }
        }
    }

    /// Brings the matrix into a reduced form and gives the column of each pivot, in order.
    pub(super) fn reduce(&mut self, limits: &Limits) -> Result<Vec<usize>> {
        let mut pivots = Vec::new();
        for column in 0..self.columns {
            limits.check()?;
            let found = (pivots.len()..self.rows).find(|&row| self.bit(row, column));
            if let Some(row) = found {
                self.swap_rows(pivots.len(), row);
                self.eliminate(pivots.len(), column);
                pivots.push(column);
            }
        }
        Ok(pivots)
    }

    /// The relations of one vector of the null space, for a column without a pivot.
    pub(super) fn dependency(&self, pivots: &[usize], free: usize) -> Vec<usize> {
        let rows = pivots.iter().enumerate();
        let chosen = rows.filter(|&(row, _)| self.bit(row, free)).map(|(_, &column)| column);
        chosen.chain([free]).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::{Error, Stop};

    /// A small matrix whose null space is known: columns 0 and 1 are equal, and column 3 is zero.
    #[test]
    fn dependencies_of_a_small_matrix() {
        let none = Limits::none();
        let mut matrix = Matrix::new(3, 4, &none).unwrap();
        for (row, column) in [(0, 0), (0, 1), (1, 2), (2, 0), (2, 1)] {
            matrix.set(row, column);
        }
        let pivots = matrix.reduce(&none).unwrap();
        assert_eq!(pivots, [0, 2]);
        assert_eq!(matrix.dependency(&pivots, 1), [0, 1]);
        assert_eq!(matrix.dependency(&pivots, 3), [3]);
    }

    /// The first one has 2^32 bytes, which an index of 32 bits can't count.
    #[test]
    fn gigantic_matrices_are_refused() {
        let limits = Limits::none().with_bytes(1 << 20);
        for (rows, columns) in [(1 << 29, 64), (usize::MAX, usize::MAX)] {
            let refusal = Matrix::new(rows, columns, &limits).err();
            assert_eq!(refusal, Some(Error::Stopped(Stop::Memory)), "{rows} x {columns}");
        }
    }
}
