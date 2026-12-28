//! The Smith normal form of an integer matrix.
//!
//! The way to the form with its transformations, the chain of divisors on the diagonal and the
//! bound on the rounds are ported from FLINT 3.6.0, `src/fmpz_mat/snf_transform.c`,
//! `snf_diagonal.c` and `snf_iter_bound.c`:
//!
//! Copyright (C) 2014 Alex J. Best
//! Copyright (C) 2023 Jean Kieffer
//! Copyright (C) 2026 Edgar Costa
//!
//! FLINT is free software: you can redistribute it and/or modify it under the terms of the GNU
//! Lesser General Public License (LGPL) as published by the Free Software Foundation; either
//! version 3 of the License, or (at your option) any later version.
//!
//! What was changed: the Hermite forms come from this crate, and the Smith form without
//! transformations is found from one square Hermite form modulo its determinant instead.

use crate::hermite::{Form, hermite, hermite_form_transform, modular};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;
use sorrel_matrix::{Matrices, Matrix};
use sorrel_ring::ZZ;

fn no_end() -> Error {
    Error::unsupported(
        "a Smith form, because the Hermite forms did not become diagonal, which is a fault",
    )
}

fn transposed(rows: &[Vec<Integer>]) -> Vec<Vec<Integer>> {
    let size = rows.first().map_or(0, Vec::len);
    (0..size).map(|j| rows.iter().map(|row| row[j].clone()).collect()).collect()
}

/// Leaves out each row and column whose pivot is 1, and says how many there were. Above a pivot 1
/// all entries are 0, so its column has no other entry, and column operations clear the rest of
/// its row. Each of them is an invariant factor 1 then.
fn without_ones(square: &mut Form) -> usize {
    let keep: Vec<usize> =
        (0..square.rows.len()).filter(|&i| !square.rows[i][i].is_one()).collect();
    let ones = square.rows.len() - keep.len();
    if ones > 0 {
        let pick = |i: &usize| keep.iter().map(|&j| square.rows[*i][j].clone()).collect();
        square.rows = keep.iter().map(pick).collect();
        square.pivots = (0..keep.len()).collect();
    }
    ones
}

fn is_diagonal(rows: &[Vec<Integer>]) -> bool {
    let is_zero =
        |(i, row): (usize, &Vec<Integer>)| (0..row.len()).all(|j| i == j || row[j].is_zero());
    rows.iter().enumerate().all(is_zero)
}

/// Replaces two numbers by their gcd and their lcm, so that the first divides the second.
fn gcd_lcm(a: &mut Integer, b: &mut Integer) {
    if a != b {
        let g = a.gcd(b);
        *b = b.exact_quotient(&g) * &*a;
        *a = g;
    }
}

/// Numbers on a diagonal, put in an order where each divides the next by replacing pairs by their
/// gcd and lcm. Ported from FLINT's `fmpz_mat_snf_diagonal`.
fn divisor_chain(mut numbers: Vec<Integer>, limits: &Limits) -> Result<Vec<Integer>> {
    for x in &mut numbers {
        *x = x.abs();
    }
    for j in (0..numbers.len()).rev() {
        limits.check()?;
        for i in 0..j {
            let (left, right) = numbers.split_at_mut(i + 1);
            gcd_lcm(&mut left[i], &mut right[0]);
        }
    }
    Ok(numbers)
}

/// The invariant factors of a square Hermite form of full rank, whose determinant is d up to its
/// sign. Hermite forms of the rows and of the columns take turns until the form is diagonal, all
/// modulo d, which the lattice of the rows and that of the columns contain times each unit vector.
///
/// Each round makes the first entry the gcd of its row, or of its column. If it divides the rest of
/// it, the next round makes that row and column zero for good. So each entry of the diagonal is
/// done after at most as many rounds as d has prime factors, and one more.
fn diagonal(mut square: Form, limits: &Limits) -> Result<Vec<Integer>> {
    let d =
        square.rows.iter().enumerate().fold(Integer::ONE, |product, (i, row)| product * &row[i]);
    let rounds = (square.rows.len() + 1) * (d.bits() + 2);
    let mut ones = 0;
    for _ in 0..rounds {
        ones += without_ones(&mut square);
        if is_diagonal(&square.rows) {
            let others = square.rows.iter().enumerate().map(|(i, row)| row[i].clone());
            return divisor_chain(
                vec![Integer::ONE; ones].into_iter().chain(others).collect(),
                limits,
            );
        }
        square = modular(transposed(&square.rows), &d, limits)?;
    }
    Err(no_end())
}

/// The invariant factors: the diagonal of the Smith normal form, from the first row on. Each
/// divides the next, and zeros come last. The product of the first k is the gcd of all
/// determinants of k rows and k columns.
///
/// The Hermite form of the rows, and if it is not square that of its columns, gives a square
/// matrix of full rank. Rows and columns whose pivot is 1 are left out, and what is left is
/// reduced modulo its determinant (Iliopoulos, "Worst-case complexity bounds on algorithms for
/// computing the canonical structure of finite abelian groups and the Hermite and Smith normal
/// forms of an integer matrix", 1989).
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_lattice::invariant_factors;
/// use sorrel_matrix::Matrix;
/// let a = Matrix::new(3, 3, [12, 6, 4, 3, 9, 6, 2, 16, 14].map(Integer::from).to_vec())?;
/// assert_eq!(invariant_factors(&a, &Limits::none())?, [1, 10, 30].map(Integer::from));
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn invariant_factors(a: &Matrix<Integer>, limits: &Limits) -> Result<Vec<Integer>> {
    let mut form = hermite(a, limits)?;
    let rank = form.rows.len();
    if rank < a.columns() {
        let columns = form.into_matrix(rank, a.columns())?.transposed();
        form = hermite(&columns, limits)?;
    }
    let mut factors = diagonal(form, limits)?;
    factors.resize(a.rows().min(a.columns()), Integer::ZERO);
    Ok(factors)
}

/// The Smith normal form: the matrix of the same shape with the invariant factors on its diagonal
/// and zeros elsewhere. Two matrices have the same form if and only if one is u * a * v of the
/// other, for matrices u and v of integers with determinant 1 or -1.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_lattice::smith_form;
/// use sorrel_matrix::Matrix;
/// let a = Matrix::new(2, 3, [2, 4, 4, -6, 6, 12].map(Integer::from).to_vec())?;
/// let s = smith_form(&a, &Limits::none())?;
/// assert_eq!(s.entries(), [2, 0, 0, 0, 6, 0].map(Integer::from));
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn smith_form(a: &Matrix<Integer>, limits: &Limits) -> Result<Matrix<Integer>> {
    let mut s = Matrices::new(ZZ).zero(a.rows(), a.columns())?;
    let columns = a.columns();
    for (i, x) in invariant_factors(a, limits)?.into_iter().enumerate() {
        s.entries_mut()[i * columns + i] = x;
    }
    Ok(s)
}

fn is_diagonal_matrix(x: &Matrix<Integer>) -> bool {
    let rows: Vec<Vec<Integer>> = (0..x.rows()).map(|i| x.row(i).to_vec()).collect();
    is_diagonal(&rows)
}

/// A bound on the rounds of Hermite forms of rows and columns before the form is diagonal. Kannan
/// and Bachem, "Polynomial algorithms for computing the Smith and Hermite normal forms of an
/// integer matrix", 1979, show that a multiple of max(m, n)^2 times the bits of the entries is
/// enough. This is FLINT's `_fmpz_mat_snf_iter_bound`, which takes 4 times as many.
fn round_bound(a: &Matrix<Integer>) -> usize {
    let size = a.rows().max(a.columns());
    let bits = a.entries().iter().map(Integer::bits).max().unwrap_or(0);
    let log = usize::BITS as usize - size.leading_zeros() as usize + 1;
    size.saturating_mul(size).saturating_mul(bits + log).saturating_mul(4).saturating_add(16)
}

/// For the diagonal entries a and b: their lcm and gcd, and the changes of two rows and two
/// columns that make them (FLINT's `fmpz_mat_snf_transform`). For s * a + t * b = g, a = g p and
/// b = g q, the rows become (row j + t row k, q row j + (t q - 1) row k), and the columns
/// (s col j + col k, (1 - s p) col j - p col k). Both changes have determinant -1.
fn pair_changes(
    a: &Integer,
    b: &Integer,
    limits: &Limits,
) -> Result<([Integer; 2], [Integer; 4], [Integer; 4])> {
    let (g, s, t) = a.extended_gcd(b, limits)?;
    let (p, q) = (a.exact_quotient(&g), b.exact_quotient(&g));
    let rows = [Integer::ONE, t.clone(), q.clone(), &t * &q - 1];
    let columns = [s.clone(), Integer::ONE, Integer::ONE - &s * &p, -&p];
    Ok(([&p * b, g], rows, columns))
}

/// Turns the diagonal entries j and k into their gcd and lcm, with the same changes of the rows
/// of u and the columns of v.
fn gcd_lcm_with(
    x: &mut Matrix<Integer>,
    [u, v]: [&mut Matrix<Integer>; 2],
    [j, k]: [usize; 2],
    limits: &Limits,
) -> Result<()> {
    let n = x.columns();
    let (a, b) = (&x.entries()[j * n + j], &x.entries()[k * n + k]);
    let ([lcm, g], rows, columns) = pair_changes(a, b, limits)?;
    x.entries_mut()[j * n + j] = g;
    x.entries_mut()[k * n + k] = lcm;
    change_rows(u, [j, k], &rows);
    change_columns(v, [j, k], &columns);
    Ok(())
}

/// Rows j and k become (c0 row j + c1 row k, c2 row j + c3 row k).
fn change_rows(u: &mut Matrix<Integer>, [j, k]: [usize; 2], c: &[Integer; 4]) {
    let width = u.columns();
    let entries = u.entries_mut();
    for i in 0..width {
        let (x, y) = (entries[j * width + i].clone(), entries[k * width + i].clone());
        entries[j * width + i] = &c[0] * &x + &c[1] * &y;
        entries[k * width + i] = &c[2] * &x + &c[3] * &y;
    }
}

/// Columns j and k become (c0 col j + c1 col k, c2 col j + c3 col k).
fn change_columns(v: &mut Matrix<Integer>, [j, k]: [usize; 2], c: &[Integer; 4]) {
    let width = v.columns();
    for row in v.entries_mut().chunks_mut(width.max(1)) {
        let (x, y) = (row[j].clone(), row[k].clone());
        row[j] = &c[0] * &x + &c[1] * &y;
        row[k] = &c[2] * &x + &c[3] * &y;
    }
}

/// Hermite forms of the rows and of the columns, with their transformations, until the form is
/// diagonal.
fn diagonal_with(
    x: &mut Matrix<Integer>,
    u: &mut Matrix<Integer>,
    v: &mut Matrix<Integer>,
    limits: &Limits,
) -> Result<()> {
    let matrices = Matrices::new(ZZ);
    for _ in 0..round_bound(x) {
        let (h, t) = hermite_form_transform(x, limits)?;
        (*x, *u) = (h, matrices.multiply(&t, u, limits)?);
        if is_diagonal_matrix(x) {
            return Ok(());
        }
        let (h, t) = hermite_form_transform(&x.transposed(), limits)?;
        (*x, *v) = (h.transposed(), matrices.multiply(v, &t.transposed(), limits)?);
        if is_diagonal_matrix(x) {
            return Ok(());
        }
    }
    Err(no_end())
}

/// The Smith normal form s as [`smith_form`] finds it, and matrices u and v with s = u * a * v whose
/// determinants are 1 or -1. Hermite forms of the rows and of the columns take turns until the
/// form is diagonal, and then pairs on the diagonal are made to divide each other.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_lattice::{smith_form, smith_form_transform};
/// use sorrel_matrix::{Matrices, Matrix};
/// use sorrel_ring::ZZ;
/// let a = Matrix::new(2, 2, [2, 0, 0, 3].map(Integer::from).to_vec())?;
/// let (s, u, v) = smith_form_transform(&a, &Limits::none())?;
/// let matrices = Matrices::new(ZZ);
/// let product = matrices.multiply(&matrices.multiply(&u, &a, &Limits::none())?, &v, &Limits::none())?;
/// assert_eq!(product, s);
/// assert_eq!(s.entries(), [1, 0, 0, 6].map(Integer::from));
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn smith_form_transform(
    a: &Matrix<Integer>,
    limits: &Limits,
) -> Result<(Matrix<Integer>, Matrix<Integer>, Matrix<Integer>)> {
    let matrices = Matrices::new(ZZ);
    let (mut x, mut u, mut v) =
        (a.clone(), matrices.identity(a.rows())?, matrices.identity(a.columns())?);
    diagonal_with(&mut x, &mut u, &mut v, limits)?;
    for j in 0..a.rows().min(a.columns()) {
        chain_from(j, &mut x, [&mut u, &mut v], limits)?;
    }
    Ok((x, u, v))
}

/// Makes diagonal entry j of a diagonal matrix divide each later one, by replacing pairs by their
/// gcd and lcm, with the same changes of u and v. Entry j divides the earlier gcds then, and the
/// later entries become multiples of it.
fn chain_from(
    j: usize,
    x: &mut Matrix<Integer>,
    [u, v]: [&mut Matrix<Integer>; 2],
    limits: &Limits,
) -> Result<()> {
    let columns = x.columns();
    for k in j + 1..x.rows().min(columns) {
        limits.check()?;
        let (first, second) = (&x.entries()[j * columns + j], &x.entries()[k * columns + k]);
        if !second.is_zero() && (first.is_zero() || second.checked_quotient(first).is_none()) {
            gcd_lcm_with(x, [&mut *u, &mut *v], [j, k], limits)?;
        }
    }
    Ok(())
}
