//! Exact arithmetic for lattices: the Gram-Schmidt data in integers, an exact test of reducedness, and
//! the integral reduction of Cohen, "A course in computational algebraic number theory", 1993,
//! algorithm 2.6.7, here for any delta.

use crate::lll::{Basis, Claim};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};

/// The Gram-Schmidt data of independent rows in integers. `d[i]` is the determinant of the Gram
/// matrix of the first i rows, so that `d[0] = 1` and b*_i has the squared length `d[i + 1] / d[i]`.
/// And `l[i][j] = d[j + 1] mu_ij` for j < i. All of these are integers (Cohen, section 2.6.3).
struct Integral {
    d: Vec<Integer>,
    l: Vec<Vec<Integer>>,
}

impl Integral {
    fn new() -> Integral {
        Integral { d: vec![Integer::ONE], l: Vec::new() }
    }

    /// Adds the data of row i, where all rows before it are known. Says false if the row depends on
    /// them.
    fn add_row(&mut self, rows: &[Vec<Integer>], i: usize) -> bool {
        let mut row: Vec<Integer> = Vec::with_capacity(i);
        for j in 0..=i {
            let mut u = Integer::dot(&rows[i], &rows[j]);
            for (k, own) in row.iter().enumerate() {
                let other = if j == i { own } else { &self.l[j][k] };
                let mut next = &self.d[k + 1] * &u;
                next.subtract_product(own, other);
                u = next.exact_quotient(&self.d[k]);
            }
            row.push(u);
        }
        let last = row.pop().unwrap_or_default();
        let is_independent = !last.is_zero();
        self.d.push(last);
        self.l.push(row);
        is_independent
    }

    /// Whether row i satisfies its conditions of the claim.
    fn satisfies(&self, i: usize, claim: &Claim) -> bool {
        if i >= claim.kept {
            // The squared length of b*_i is above the bound.
            return self.d[i + 1] > claim.bound * &self.d[i];
        }
        let (delta, eta) = (claim.parameters.delta(), claim.parameters.eta());
        let size_reduced = (0..i)
            .all(|j| eta.denominator() * self.l[i][j].abs() <= eta.numerator() * &self.d[j + 1]);
        size_reduced && (i == 0 || self.lovasz(i, delta))
    }

    /// Lovász's condition for rows i - 1 and i: delta d_i^2 <= d_(i+1) d_(i-1) + l_(i,i-1)^2.
    fn lovasz(&self, i: usize, delta: &Fraction) -> bool {
        let mut right = &self.d[i + 1] * &self.d[i - 1];
        right.add_product(&self.l[i][i - 1], &self.l[i][i - 1]);
        delta.numerator() * &self.d[i] * &self.d[i] <= delta.denominator() * &right
    }

    /// Makes |mu_kj| <= 1/2 by subtracting the nearest multiple of row j from row k.
    fn size_reduce(&mut self, basis: &mut Basis, k: usize, j: usize) -> Result<()> {
        let twice = &self.l[k][j] * 2;
        if twice.abs() <= self.d[j + 1] {
            return Ok(());
        }
        let below = &self.d[j + 1] * 2;
        let q = (twice + &self.d[j + 1]).div_rem(&below)?.0;
        basis.subtract(k, j, &q, usize::MAX);
        self.l[k][j].subtract_product(&q, &self.d[j + 1]);
        let (head, tail) = self.l.split_at_mut(k);
        for (target, source) in tail[0][..j].iter_mut().zip(&head[j][..j]) {
            target.subtract_product(&q, source);
        }
        Ok(())
    }

    /// Size-reduces row k against row k - 1, and swaps them if Lovász's condition fails. Says whether
    /// they were swapped.
    fn reduce_pair(&mut self, basis: &mut Basis, k: usize, delta: &Fraction) -> Result<bool> {
        self.size_reduce(basis, k, k - 1)?;
        if self.lovasz(k, delta) {
            return Ok(false);
        }
        self.swap(basis, k, self.l.len() - 1);
        Ok(true)
    }

    /// Swaps rows k - 1 and k, and changes the data of the rows up to `last` (Cohen, sub-algorithm
    /// SWAPI).
    fn swap(&mut self, basis: &mut Basis, k: usize, last: usize) {
        basis.swap(k - 1, k);
        let (head, tail) = self.l.split_at_mut(k);
        head[k - 1].swap_with_slice(&mut tail[0][..k - 1]);
        let lambda = self.l[k][k - 1].clone();
        let mut b = &self.d[k - 1] * &self.d[k + 1];
        b.add_product(&lambda, &lambda);
        let b = b.exact_quotient(&self.d[k]);
        for i in k + 1..=last {
            let t = self.l[i][k].clone();
            let mut new = &self.d[k + 1] * &self.l[i][k - 1];
            new.subtract_product(&lambda, &t);
            self.l[i][k] = new.exact_quotient(&self.d[k]);
            let mut other = &b * &t;
            other.add_product(&lambda, &self.l[i][k]);
            self.l[i][k - 1] = other.exact_quotient(&self.d[k + 1]);
        }
        self.d[k] = b;
    }

    /// How many rows are kept: each one at the end whose b* is longer than the bound is left out.
    fn kept(&self, bound: Option<&Integer>) -> usize {
        let mut kept = self.l.len();
        while let Some(bound) = bound
            && kept > 0
            && self.d[kept] > bound * &self.d[kept - 1]
        {
            kept -= 1;
        }
        kept
    }
}

/// Whether rows without a zero row in front satisfy the claim, with exact integers.
pub(crate) fn is_reduced(rows: &[Vec<Integer>], claim: &Claim, limits: &Limits) -> Result<bool> {
    let mut data = Integral::new();
    for i in 0..rows.len() {
        limits.check()?;
        if !data.add_row(rows, i) || !data.satisfies(i, claim) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Reduces independent rows with exact integers, so that |mu| <= 1/2, and says how many of them are
/// kept when the rows at the end whose b* is longer than the bound are left out.
pub(crate) fn reduce(
    basis: &mut Basis,
    delta: &Fraction,
    bound: Option<&Integer>,
    limits: &Limits,
) -> Result<usize> {
    let mut data = Integral::new();
    let mut k = 0;
    while k < basis.rows.len() {
        limits.check()?;
        if k == data.l.len() && !data.add_row(&basis.rows, k) {
            return Err(Error::unsupported("an exact reduction of rows that depend on each other"));
        }
        if k > 0 && data.reduce_pair(basis, k, delta)? {
            k = (k - 1).max(1);
            continue;
        }
        for j in (0..k.saturating_sub(1)).rev() {
            data.size_reduce(basis, k, j)?;
        }
        k += 1;
    }
    Ok(data.kept(bound))
}
