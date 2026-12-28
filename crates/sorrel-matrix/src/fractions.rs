//! Matrices of fractions, which become matrices of integers.

use crate::{Matrix, integers};
use sorrel_base::{Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::common_denominator;

/// Each row times its own common denominator, and these denominators.
pub(crate) fn whole_rows(a: &Matrix<Fraction>) -> Result<(Matrix<Integer>, Vec<Integer>)> {
    let mut entries = Vec::with_capacity(a.entries().len());
    let mut denominators = Vec::with_capacity(a.rows());
    for i in 0..a.rows() {
        let (mut row, denominator) = common_denominator(a.row(i));
        entries.append(&mut row);
        denominators.push(denominator);
    }
    Ok((Matrix::new(a.rows(), a.columns(), entries)?, denominators))
}

pub(crate) fn determinant(a: &Matrix<Fraction>, limits: &Limits) -> Result<Fraction> {
    let (whole, denominators) = whole_rows(a)?;
    let below = denominators.iter().fold(Integer::ONE, |product, x| product * x);
    Fraction::new(integers::determinant(&whole, limits)?, below)
}

pub(crate) fn charpoly(a: &Matrix<Fraction>, limits: &Limits) -> Result<Vec<Fraction>> {
    // The roots grow with the matrix, so each coefficient has its own power of the denominator.
    let (entries, denominator) = common_denominator(a.entries());
    let whole = Matrix::new(a.rows(), a.columns(), entries)?;
    let mut power = Integer::ONE;
    let mut out = Vec::with_capacity(a.rows() + 1);
    for coefficient in integers::charpoly(&whole, limits)?.into_iter().rev() {
        out.push(Fraction::new(coefficient, power.clone())?);
        power *= &denominator;
    }
    out.reverse();
    Ok(out)
}

/// The only x with a * x = b.
pub(crate) fn solve(
    a: &Matrix<Fraction>,
    b: &Matrix<Fraction>,
    limits: &Limits,
) -> Result<Matrix<Fraction>> {
    let (whole, _) = whole_rows(&a.beside(b)?)?;
    let size = a.columns();
    let left = whole.part(0..a.rows(), 0..size)?;
    let right = whole.part(0..a.rows(), size..size + b.columns())?;
    let (above, below) = integers::solve(&left, &right, limits)?;
    above.try_map(|x| Fraction::new(x.clone(), below.clone()))
}
