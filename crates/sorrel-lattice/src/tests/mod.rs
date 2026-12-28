//! Tests of the crate. Each result is checked in a second way, by the definition where that is
//! possible.

mod forms;
mod lll;

use sorrel_base::{Limits, Random};
use sorrel_int::Integer;
use sorrel_matrix::Matrix;

const NONE: Limits = Limits::none();

fn integers(rows: usize, columns: usize, entries: &[i64]) -> Matrix<Integer> {
    Matrix::new(rows, columns, entries.iter().map(|&x| Integer::from(x)).collect()).unwrap()
}

fn random_integer(random: &mut Random, bits: usize) -> Integer {
    let digits = random.digits(bits.div_ceil(64), 0);
    let size = &Integer::from_digits(false, &digits) >> (64 * digits.len() - bits);
    if random.word().is_multiple_of(2) { size } else { -size }
}

fn random_matrix(random: &mut Random, rows: usize, columns: usize, bits: usize) -> Matrix<Integer> {
    let entries = (0..rows * columns).map(|_| random_integer(random, bits)).collect();
    Matrix::new(rows, columns, entries).unwrap()
}

fn rows_of(a: &Matrix<Integer>) -> Vec<Vec<Integer>> {
    (0..a.rows()).map(|i| a.row(i).to_vec()).collect()
}
