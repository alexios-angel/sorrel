//! The Hermite normal form of the lattice that the rows of an integer matrix span.
//!
//! Parts of this file are ported from FLINT 3.6.0, `src/fmpz_mat/hnf_classical.c`,
//! `hnf_modular.c` and `hnf_pernet_stein.c`:
//!
//! Copyright (C) 2014 Alex J. Best
//! Copyright (C) 2014, 2015 Alex J. Best
//!
//! FLINT is free software: you can redistribute it and/or modify it under the terms of the GNU
//! Lesser General Public License (LGPL) as published by the Free Software Foundation; either
//! version 3 of the License, or (at your option) any later version.
//!
//! What was changed: the rows are lists of `Integer`, and a row that is added to a Hermite form is
//! put in its place by a search instead of swaps. The rows for the method of Pernet and Stein are
//! chosen modulo a prime so that the first determinant can't be zero, and the second row is the
//! first one that makes the second determinant nonzero. The second determinant comes from the
//! first and the solution of the equations. The last row of the square part is not replaced by a
//! random one: the equations are solved with the row c that is there. The entries are reduced
//! modulo the determinant before the modular algorithm starts.

use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_matrix::{Matrices, Matrix};
use sorrel_ring::{PrimeField, QQ, Ring, ZZ, common_denominator, word_primes};

/// Euclid's algorithm in each column is faster than the method of Pernet and Stein below this many
/// rows or columns, for entries of at most so many bits. Both took about as long there for random
/// square matrices: for example 0.9 and 1.1 ms with 20 rows of 8 bits, 0.9 and 1.0 ms with 8 rows
/// of 64 bits, and 4.9 and 4.5 ms with 56 rows of the numbers -1, 0 and 1.
const EUCLID_BELOW: [(usize, usize); 9] =
    [(1, 54), (2, 46), (4, 33), (8, 22), (16, 15), (32, 11), (64, 9), (128, 6), (usize::MAX, 5)];

/// How many primes the method of Pernet and Stein tries. A prime fails only if it divides one of a
/// few determinants, which hardly ever happens.
const PRIMES: usize = 3;

/// The nonzero rows of a Hermite form, and the column of the pivot of each.
pub(crate) struct Form {
    pub(crate) rows: Vec<Vec<Integer>>,
    pub(crate) pivots: Vec<usize>,
}

fn fault() -> Error {
    Error::unsupported(
        "a Hermite form, because a division that has to be exact was not, which is a fault",
    )
}

/// Subtracts q times `source` from `target`, from column j on.
fn subtract(target: &mut [Integer], source: &[Integer], q: &Integer, j: usize) {
    for (x, y) in target[j..].iter_mut().zip(&source[j..]) {
        if !y.is_zero() {
            x.subtract_product(q, y);
        }
    }
}

/// Changes the sign of a row whose entry in column j is negative.
fn make_positive(row: &mut [Integer], j: usize) {
    if row[j].is_negative() {
        row[j..].iter_mut().for_each(|x| *x = -std::mem::take(x));
    }
}

/// Makes the entries above the pivot in row k and column j at least 0 and smaller than the pivot.
fn reduce_above(rows: &mut [Vec<Integer>], k: usize, j: usize) -> Result<()> {
    let (above, below) = rows.split_at_mut(k);
    let pivot = &below[0];
    for row in above {
        let q = row[j].div_rem(&pivot[j])?.0;
        if !q.is_zero() {
            subtract(row, pivot, &q, j);
        }
    }
    Ok(())
}

/// Makes `row[j]` zero with `top`, whose first entries are zero like those of `row`, by a change of
/// both rows with determinant 1. Then `top[j]` is the gcd of both entries.
fn eliminate(top: &mut [Integer], row: &mut [Integer], j: usize, limits: &Limits) -> Result<()> {
    if let Some(q) = row[j].checked_quotient(&top[j]) {
        subtract(row, top, &q, j);
        return Ok(());
    }
    let (g, u, v) = top[j].extended_gcd(&row[j], limits)?;
    let (a, b) = (top[j].exact_quotient(&g), row[j].exact_quotient(&g));
    for (x, y) in top[j..].iter_mut().zip(&mut row[j..]) {
        let new = &u * &*x + &v * &*y;
        *y = &a * &*y - &b * &*x;
        *x = new;
    }
    Ok(())
}

impl Form {
    /// Makes the entries above every pivot at least 0 and smaller than the pivot. A pivot changes
    /// only columns from its own on, so the earlier ones stay reduced.
    fn reduce(&mut self, limits: &Limits) -> Result<()> {
        for (k, &j) in self.pivots.iter().enumerate() {
            limits.check()?;
            reduce_above(&mut self.rows, k, j)?;
        }
        Ok(())
    }

    /// Adds a row to the lattice, and the rows stay a Hermite form. This is `add_rows` of FLINT's
    /// `hnf_pernet_stein.c` for one row.
    fn add(&mut self, mut row: Vec<Integer>, limits: &Limits) -> Result<()> {
        let mut start = 0;
        for (i, &j) in self.pivots.iter().enumerate() {
            limits.check()?;
            // An entry before the pivot makes the row a new pivot row there.
            if row[start..j].iter().any(|x| !x.is_zero()) {
                break;
            }
            start = j + 1;
            if !row[j].is_zero() {
                eliminate(&mut self.rows[i], &mut row, j, limits)?;
            }
        }
        // Even if the row became zero, pivot rows may have changed.
        if let Some(j) = row.iter().position(|x| !x.is_zero()) {
            make_positive(&mut row, j);
            let place = self.pivots.partition_point(|&pivot| pivot < j);
            self.rows.insert(place, row);
            self.pivots.insert(place, j);
        }
        self.reduce(limits)
    }

    /// The matrix with these rows and zero rows after them.
    pub(crate) fn into_matrix(mut self, rows: usize, columns: usize) -> Result<Matrix<Integer>> {
        self.rows.resize(rows, vec![Integer::ZERO; columns]);
        Matrix::new(rows, columns, self.rows.into_iter().flatten().collect())
    }
}

/// Makes the entries below row k in column j zero with row k, whose entry there is not zero, and
/// says whether they were all zero already.
fn reduce_below(rows: &mut [Vec<Integer>], k: usize, j: usize, limits: &Limits) -> Result<bool> {
    let (top, below) = rows.split_at_mut(k + 1);
    let pivot = &top[k];
    let mut were_zero = true;
    for row in below.iter_mut().filter(|row| !row[j].is_zero()) {
        limits.check()?;
        let q = row[j].div_rem(&pivot[j])?.0;
        subtract(row, pivot, &q, j);
        were_zero = false;
    }
    Ok(were_zero)
}

/// Makes the entry in row k and column j the positive gcd of the column from row k down, and the
/// entries below it zero. Says whether there is such a pivot, which there is unless they are all
/// zero.
fn euclid(rows: &mut [Vec<Integer>], k: usize, j: usize, limits: &Limits) -> Result<bool> {
    loop {
        let nonzero = (k..rows.len()).filter(|&i| !rows[i][j].is_zero());
        let Some(smallest) = nonzero.min_by(|&a, &b| rows[a][j].compare_sizes(&rows[b][j])) else {
            return Ok(false);
        };
        rows.swap(k, smallest);
        make_positive(&mut rows[k], j);
        // Each remainder is smaller than the pivot, so this ends.
        if reduce_below(rows, k, j, limits)? {
            return Ok(true);
        }
    }
}

/// The Hermite form by Euclid's algorithm in one column after the other. The entries can grow in
/// large matrices, but for small ones this is the fastest way. Ported from FLINT's
/// `fmpz_mat_hnf_classical`.
fn classical(mut rows: Vec<Vec<Integer>>, limits: &Limits) -> Result<Form> {
    let columns = rows.first().map_or(0, Vec::len);
    let mut pivots = Vec::new();
    for j in 0..columns {
        let k = pivots.len();
        if k == rows.len() {
            break;
        }
        if euclid(&mut rows, k, j, limits)? {
            reduce_above(&mut rows, k, j)?;
            pivots.push(j);
        }
    }
    // The rows below the last pivot are zero.
    rows.truncate(pivots.len());
    Ok(Form { rows, pivots })
}

/// Reduces the entries of a row modulo r, to at least 0 and below r.
fn reduce_modulo(row: &mut [Integer], r: &Integer) -> Result<()> {
    for x in row {
        if x.is_negative() || x.compare_sizes(r).is_ge() {
            *x = x.div_rem(r)?.1;
        }
    }
    Ok(())
}

/// Makes the entries below row k in column k zero, by changes of row k with each row below and
/// reductions modulo r.
fn combine_below(rows: &mut [Vec<Integer>], k: usize, r: &Integer, limits: &Limits) -> Result<()> {
    let (top, below) = rows.split_at_mut(k + 1);
    let pivot = &mut top[k];
    for row in below.iter_mut().filter(|row| !row[k].is_zero()) {
        limits.check()?;
        eliminate(pivot, row, k, limits)?;
        reduce_modulo(&mut pivot[k..], r)?;
        reduce_modulo(&mut row[k..], r)?;
    }
    Ok(())
}

/// Multiplies row k by u modulo r, where u * pivot + v * r = g is the gcd of the pivot and r. The
/// pivot becomes g then, which is returned.
fn make_pivot(row: &mut [Integer], k: usize, r: &Integer, limits: &Limits) -> Result<Integer> {
    let (g, u, _) = row[k].extended_gcd(r, limits)?;
    for x in &mut row[k..] {
        *x = (&u * &*x).div_rem(r)?.1;
    }
    if row[k].is_zero() {
        row[k] = r.clone();
    }
    Ok(g)
}

/// The Hermite form of rows of n entries that span a lattice of rank n, for a positive multiple d
/// of the determinant of that lattice. The lattice contains d times each unit vector then, so all
/// work is done modulo divisors of d and the numbers stay short (Domich, Kannan and Trotter,
/// "Hermite normal form computation using modulo determinant arithmetic", 1987). Ported from
/// FLINT's `fmpz_mat_hnf_modular`.
///
/// The rest r is d divided by the pivots so far. It is a multiple of the determinant of the part
/// of the lattice in the later columns, so that part contains r times each unit vector.
pub(crate) fn modular(mut rows: Vec<Vec<Integer>>, d: &Integer, limits: &Limits) -> Result<Form> {
    let columns = rows.first().map_or(0, Vec::len);
    if rows.len() < columns || d.is_zero() || d.is_negative() {
        return Err(Error::invalid("the modular Hermite form needs a lattice of full rank"));
    }
    for row in &mut rows {
        reduce_modulo(row, d)?;
    }
    let mut r = d.clone();
    for k in 0..columns {
        if rows[k][k].is_zero() {
            rows[k][k] = r.clone();
        }
        combine_below(&mut rows, k, &r, limits)?;
        let g = make_pivot(&mut rows[k], k, &r, limits)?;
        reduce_above(&mut rows, k, k)?;
        r = r.exact_quotient(&g);
    }
    rows.truncate(columns);
    Ok(Form { rows, pivots: (0..columns).collect() })
}

/// The columns of the pivots of the echelon form modulo a prime.
fn pivots_modulo(a: &Matrix<Integer>, field: PrimeField, limits: &Limits) -> Result<Vec<usize>> {
    let reduced = a.map(|x| field.integer(x));
    Ok(Matrices::new(field).echelon(&reduced, limits)?.pivots)
}

/// Rows and columns for the method of Pernet and Stein, chosen modulo a prime.
struct Choice {
    /// The columns of the pivots modulo the prime. Those of the Hermite form are the same unless
    /// the prime divides one of a few determinants.
    pivots: Vec<usize>,
    /// Rows that are independent in the columns of all pivots but the last.
    rows: Vec<usize>,
}

impl Choice {
    fn new(a: &Matrix<Integer>, field: PrimeField, limits: &Limits) -> Result<Choice> {
        let pivots = pivots_modulo(a, field, limits)?;
        let all: Vec<usize> = (0..a.rows()).collect();
        let left = &pivots[..pivots.len().saturating_sub(1)];
        let rows = pivots_modulo(&a.select(&all, left)?.transposed(), field, limits)?;
        Ok(Choice { pivots, rows })
    }
}

/// The solution x of a * x = b for a square matrix a of full rank, as numerators over one
/// denominator.
fn solve(
    a: &Matrix<Integer>,
    b: &Matrix<Integer>,
    limits: &Limits,
) -> Result<(Matrix<Integer>, Integer)> {
    let fractions = |m: &Matrix<Integer>| m.map(|x| Fraction::from(x.clone()));
    let x = Matrices::new(QQ).solve(&fractions(a), &fractions(b), limits)?;
    let (numerators, denominator) = common_denominator(x.entries());
    Ok((Matrix::new(x.rows(), x.columns(), numerators)?, denominator))
}

/// What the method of Pernet and Stein solves with fractions. The rows of the choice in the
/// columns of all pivots but the last, the left ones, form a square matrix M of full rank. Its
/// last row is c, and the rows before it are B.
struct Parts<'a> {
    a: &'a Matrix<Integer>,
    left: &'a [usize],
    /// All other columns.
    right: Vec<usize>,
    rows: &'a [usize],
    /// The determinant of M.
    determinant: Integer,
    /// The x with M x = (the rows in the right columns, beside the last unit vector), as numerators
    /// over one denominator. The last column k is orthogonal to the rows of B, and c * k = 1.
    solution: Matrix<Integer>,
    denominator: Integer,
}

impl<'a> Parts<'a> {
    fn new(a: &'a Matrix<Integer>, choice: &'a Choice, limits: &Limits) -> Result<Parts<'a>> {
        let left = &choice.pivots[..choice.pivots.len() - 1];
        let right: Vec<usize> =
            (0..a.columns()).filter(|j| left.binary_search(j).is_err()).collect();
        let square = a.select(&choice.rows, left)?;
        let determinant = Matrices::new(ZZ).determinant(&square, limits)?;
        let last = |i: usize| Integer::from(i64::from(i + 1 == left.len()));
        let unit = Matrix::new(left.len(), 1, (0..left.len()).map(last).collect())?;
        let others = a.select(&choice.rows, &right)?.beside(&unit)?;
        let (solution, denominator) = solve(&square, &others, limits)?;
        let rows = &choice.rows;
        Ok(Parts { a, left, right, rows, determinant, solution, denominator })
    }

    /// Column j of the numerators of the solution.
    fn column(&self, j: usize) -> Vec<Integer> {
        (0..self.solution.rows()).map(|i| self.solution.row(i)[j].clone()).collect()
    }

    /// The determinant of B with row i below it in the left columns. It is the determinant of M
    /// times the product of row i with k, because both matrices differ only in the last row.
    fn determinant_with(&self, i: usize, k: &[Integer]) -> Result<Integer> {
        let mut product = Integer::ZERO;
        for (&j, x) in self.left.iter().zip(k) {
            product.add_product(&self.a.row(i)[j], x);
        }
        (product * &self.determinant).checked_quotient(&self.denominator).ok_or_else(fault)
    }

    /// The row d, which is the first row outside the choice whose determinant with B is not zero,
    /// or else the first row outside it. With g = s * det M + t * det [B; d] the gcd of both
    /// determinants, this gives g and the row s * c + t * d.
    fn combined_row(&self, limits: &Limits) -> Result<(Integer, Vec<Integer>)> {
        let k = self.column(self.right.len());
        let mut first = None;
        for i in (0..self.a.rows()).filter(|i| !self.rows.contains(i)) {
            limits.check()?;
            let second = self.determinant_with(i, &k)?;
            if !second.is_zero() {
                return self.combine(i, &second, limits);
            }
            first.get_or_insert(i);
        }
        self.combine(first.ok_or_else(fault)?, &Integer::ZERO, limits)
    }

    fn combine(
        &self,
        d: usize,
        second: &Integer,
        limits: &Limits,
    ) -> Result<(Integer, Vec<Integer>)> {
        let c = self.rows[self.rows.len() - 1];
        let (g, s, t) = self.determinant.extended_gcd(second, limits)?;
        let row = self.a.row(c).iter().zip(self.a.row(d)).map(|(x, y)| &s * x + &t * y);
        Ok((g, row.collect()))
    }

    /// The Hermite form of the rows B and w = s * c + t * d in all columns, where g is the
    /// determinant of their left part.
    fn top(&self, w: &[Integer], g: &Integer, limits: &Limits) -> Result<Vec<Vec<Integer>>> {
        let pick = |row: &[Integer]| -> Vec<Integer> {
            self.left.iter().map(|&j| row[j].clone()).collect()
        };
        let count = self.rows.len();
        let mut square: Vec<Vec<Integer>> =
            self.rows[..count - 1].iter().map(|&i| pick(self.a.row(i))).collect();
        square.push(pick(w));
        let left = modular(square, g, limits)?;
        let right = self.right_columns(&left, w, g, limits)?;
        Ok(self.join(left, right))
    }

    /// Rows with the entries of a form in the left columns and the given right columns.
    fn join(&self, left: Form, right: Vec<Vec<Integer>>) -> Vec<Vec<Integer>> {
        let mut rows = vec![vec![Integer::ZERO; self.a.columns()]; left.rows.len()];
        for (row, entries) in rows.iter_mut().zip(left.rows) {
            for (&j, x) in self.left.iter().zip(entries) {
                row[j] = x;
            }
        }
        for (&j, column) in self.right.iter().zip(right) {
            for (row, x) in rows.iter_mut().zip(column) {
                row[j] = x;
            }
        }
        rows
    }

    /// The right columns of the Hermite form of [B; w]. If C is its left part, they are
    /// H * C^-1 times its right part, for the Hermite form H of C. With y = M^-1 times the right
    /// part of [B; c], the solution of C x = (right part of [B; w]) is x = y + alpha * k, where
    /// alpha makes w * x right. Since w * k = g / det M, alpha = (w_j - w * y) * det M / g.
    fn right_columns(
        &self,
        h: &Form,
        w: &[Integer],
        g: &Integer,
        limits: &Limits,
    ) -> Result<Vec<Vec<Integer>>> {
        let left: Vec<Integer> = self.left.iter().map(|&j| w[j].clone()).collect();
        let k = self.column(self.right.len());
        // x = (g * q * y + beta * k) / (g * q^2) with the denominator q of y and k.
        let scale = g * &self.denominator;
        let below = &scale * &self.denominator;
        let mut columns = Vec::with_capacity(self.right.len());
        for (place, &j) in self.right.iter().enumerate() {
            limits.check()?;
            let y = self.column(place);
            let beta = (&w[j] * &self.denominator - Integer::dot(&left, &y)) * &self.determinant;
            let x: Vec<Integer> = y.iter().zip(&k).map(|(a, b)| a * &scale + &beta * b).collect();
            columns.push(times_exactly(h, &x, &below)?);
        }
        Ok(columns)
    }
}

/// The rows of h times x, divided by a number that has to divide them.
fn times_exactly(h: &Form, x: &[Integer], below: &Integer) -> Result<Vec<Integer>> {
    let entry = |row: &Vec<Integer>| Integer::dot(row, x).checked_quotient(below).ok_or_else(fault);
    h.rows.iter().map(entry).collect()
}

/// Whether the first entry that is not zero in each row is in the column of its pivot.
fn is_echelon(rows: &[Vec<Integer>], pivots: &[usize]) -> bool {
    rows.iter().zip(pivots).all(|(row, &j)| row.iter().position(|x| !x.is_zero()) == Some(j))
}

/// The Hermite form by the method of Pernet and Stein, "Fast computation of Hermite normal forms
/// of random integer matrices", 2010, as in FLINT's `fmpz_mat_hnf_pernet_stein`. Nothing if the
/// prime of the choice was a bad one.
///
/// Two determinants of random rows have a small gcd g. The Hermite form of the square part of the
/// rows B and s * c + t * d, whose determinant is g, is found modulo g, so all its numbers are
/// short. The other columns follow from one system of equations. Then c, d and all the other rows
/// are added one by one.
fn pernet_stein(a: &Matrix<Integer>, choice: &Choice, limits: &Limits) -> Result<Option<Form>> {
    if choice.rows.len() + 1 != choice.pivots.len() {
        return Ok(None);
    }
    let parts = Parts::new(a, choice, limits)?;
    let (g, w) = parts.combined_row(limits)?;
    let rows = parts.top(&w, &g, limits)?;
    if !is_echelon(&rows, parts.left) {
        return Ok(None);
    }
    let mut form = Form { rows, pivots: parts.left.to_vec() };
    let c = choice.rows[choice.rows.len() - 1];
    let others = (0..a.rows()).filter(|i| !choice.rows.contains(i));
    for i in std::iter::once(c).chain(others) {
        form.add(a.row(i).to_vec(), limits)?;
    }
    Ok(Some(form))
}

/// The Hermite form by the method of Pernet and Stein with one of a few primes, or nothing if the
/// rank is below 3 or all these primes were bad.
pub(crate) fn by_pernet_stein(a: &Matrix<Integer>, limits: &Limits) -> Result<Option<Form>> {
    for field in word_primes().take(PRIMES) {
        let choice = Choice::new(a, field, limits)?;
        if choice.pivots.len() < 3 {
            return Ok(None);
        }
        if let Some(form) = pernet_stein(a, &choice, limits)? {
            return Ok(Some(form));
        }
    }
    Ok(None)
}

/// The Hermite form by Euclid's algorithm.
pub(crate) fn by_euclid(a: &Matrix<Integer>, limits: &Limits) -> Result<Form> {
    classical((0..a.rows()).map(|i| a.row(i).to_vec()).collect(), limits)
}

/// The Hermite form, by the method of Pernet and Stein for large matrices of rank at least 3, and
/// by Euclid's algorithm for the others.
pub(crate) fn hermite(a: &Matrix<Integer>, limits: &Limits) -> Result<Form> {
    let bits = a.entries().iter().map(Integer::bits).max().unwrap_or(0);
    let below = EUCLID_BELOW.iter().find(|&&(most, _)| bits <= most).map_or(0, |&(_, below)| below);
    if a.rows().min(a.columns()) >= below
        && let Some(form) = by_pernet_stein(a, limits)?
    {
        return Ok(form);
    }
    by_euclid(a, limits)
}

/// The Hermite normal form of the lattice that the rows span. Its rows are in echelon form, each
/// pivot is positive, the entries above a pivot are at least 0 and smaller than it, and zero rows
/// come last. Two matrices have the same form if and only if their rows span the same lattice.
///
/// Large matrices are done by the method of Pernet and Stein, "Fast computation of Hermite normal
/// forms of random integer matrices", 2010, where most of the work is done modulo a short
/// determinant.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_lattice::hermite_form;
/// use sorrel_matrix::Matrix;
/// let a = Matrix::new(2, 2, [2, 4, 3, 5].map(Integer::from).to_vec())?;
/// let h = hermite_form(&a, &Limits::none())?;
/// assert_eq!(h.entries(), [1, 1, 0, 2].map(Integer::from));
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn hermite_form(a: &Matrix<Integer>, limits: &Limits) -> Result<Matrix<Integer>> {
    hermite(a, limits)?.into_matrix(a.rows(), a.columns())
}

/// The Hermite normal form h as [`hermite_form`] finds it, and a matrix u with h = u * a whose
/// determinant is 1 or -1. Both come from the Hermite form of a beside the identity.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_lattice::hermite_form_transform;
/// use sorrel_matrix::{Matrices, Matrix};
/// use sorrel_ring::ZZ;
/// let a = Matrix::new(2, 2, [2, 4, 3, 5].map(Integer::from).to_vec())?;
/// let (h, u) = hermite_form_transform(&a, &Limits::none())?;
/// assert_eq!(Matrices::new(ZZ).multiply(&u, &a, &Limits::none())?, h);
/// assert_eq!(u.entries(), [-1, 1, 3, -2].map(Integer::from));
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn hermite_form_transform(
    a: &Matrix<Integer>,
    limits: &Limits,
) -> Result<(Matrix<Integer>, Matrix<Integer>)> {
    let (m, n) = (a.rows(), a.columns());
    let entries = m.saturating_mul(n.saturating_add(m));
    let _room = limits.room(entries.saturating_mul(size_of::<Integer>()))?;
    let joined = a.beside(&Matrices::new(ZZ).identity(m)?)?;
    let both = hermite(&joined, limits)?.into_matrix(m, n + m)?;
    Ok((both.part(0..m, 0..n)?, both.part(0..m, n..n + m)?))
}
