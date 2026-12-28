//! The knapsack method of van Hoeij for polynomials with many factors modulo p ("Factoring
//! polynomials and the knapsack problem", 2002), as Hart, van Hoeij and Novocin describe it in
//! "Practical polynomial factoring in polynomial time", 2011.
//!
//! The factors g_1, ..., g_r of f modulo P = p^a are known. Each factor h of f over the integers is a
//! number times the product of some of them, and a vector of 0s and 1s says which. The vectors of the
//! irreducible factors span a lattice L. For a factor h, (f / h) h' has small coefficients, and modulo
//! P it is the sum of (f / g_i) g_i' over the g_i of h. So a vector of L gives small sums of its
//! entries times the coefficients n of the (f / g_i) g_i', modulo P, and most other vectors don't.
//! Such a column of coefficients, scaled down, is added to a lattice that contains L, and the
//! reduction by Lenstra, Lenstra and Lovász throws away the rows whose Gram-Schmidt vectors are
//! longer than a vector of L can become. The rows that are left span a lattice that still holds L.
//!
//! If two of the first r columns of the rows are equal, they are equal in each vector of L, so g_i
//! and g_j belong to the same irreducible factor. The sets of equal columns are therefore each part
//! of the set of one irreducible factor. If c times the product of the g_i of such a set, taken from
//! -P/2 to P/2, divides f, it is a factor of f whose factors modulo p are exactly those g_i, so it is
//! that whole irreducible factor. When this holds for all sets but the largest, what is left of f is
//! the last irreducible factor. Every bound on the way is proven, so the factors are.
//!
//! Ported from FLINT 3.6.0, `src/fmpz_poly_factor/factor_van_hoeij.c`, `CLD_mat.c` and
//! `van_hoeij_check_if_solved.c`, `src/fmpz_mat/next_col_van_hoeij.c` and `col_partition.c`, and
//! `src/fmpz_poly/CLD_bound.c`:
//!
//! ```text
//! Copyright (C) 2010, 2011, 2016, 2020 William Hart
//! Copyright (C) 2010, 2011 Andy Novocin
//! Copyright (C) 2024 Fredrik Johansson
//! ```
//!
//! FLINT is under the GNU LGPL, version 3 or later. What was changed: FLINT keeps one bound for the
//! squared length of the rows of the factors, (r + 1) 2^(2 weight). Here it grows with a proven bound
//! of the entry of each new column, rounding errors included, so that the row of a factor is never
//! thrown away. Columns are rounded to the nearest integer instead of cut off. The bounds of the
//! coefficients of (f / h) h' are worked out exactly at a rational point instead of in doubles. The
//! columns of each end are worked out in batches of four and more that double as they are needed,
//! where FLINT works out 10 to 50 of both ends at a time. Primes that divide f(0) are not used, so
//! that the lowest coefficients of the g_i are units. The product of each set is taken times the
//! highest coefficient of f, and sets of equal columns are found by comparing them instead of their
//! hashes.

use crate::hensel::Lifting;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_lattice::{Parameters, lll_with_removal};
use sorrel_matrix::Matrix;
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{Integers, LongResiduesModN, PrimeField, Ring, ZZ};

/// The rows of a lattice that contains the vectors of the irreducible factors. In the first `count`
/// entries, the rows are 2^weight times vectors of integers; after them comes one entry for each
/// column added.
struct Lattice {
    rows: Vec<Vec<Integer>>,
    count: usize,
    weight: usize,
    /// A bound of the squared length of the row of each irreducible factor.
    bound: Integer,
}

/// What the columns are made from.
struct Work<'a> {
    f: &'a Poly<Integers>,
    /// The factors modulo P, with 1 as their highest coefficients.
    local: &'a [Vec<Integer>],
    modulus: &'a Integer,
}

/// The bounds of the coefficients of (f / h) h' for the factors h of f, worked out when needed.
struct Bounds<'a> {
    f: &'a [Integer],
    known: Vec<Option<Integer>>,
}

/// The irreducible factors over the integers of f, which has no square factors, no common factor of
/// its coefficients, a highest coefficient above zero and a constant coefficient that isn't zero,
/// from its factors modulo p. Modulo p^enough, the products of those would show the factors.
pub(crate) fn knapsack(
    f: &Poly<Integers>,
    field: &PrimeField,
    factors: Vec<Vec<u64>>,
    enough: u64,
    limits: &Limits,
) -> Result<Vec<Poly<Integers>>> {
    let p = Integer::from(field.modulus().value());
    let mut lattice = Lattice::new(factors.len());
    let mut bounds = Bounds { f, known: vec![None; f.len() - 1] };
    let mut exponent = enough.min(first_exponent(&mut bounds, factors.len(), &p)?);
    let mut lifting = Lifting::new(f, field, factors, limits)?;
    // The method ends long before this; the bound only keeps it from running for ever.
    while exponent <= 64 * enough {
        let local = lifting.factors(exponent, limits)?;
        let modulus = p.power(exponent);
        let work = Work { f, local: &local, modulus: &modulus };
        if let Some(found) = work.solve(&lattice, limits)? {
            return Ok(found);
        }
        if let Some(found) = work.add_columns(&mut lattice, &mut bounds, limits)? {
            return Ok(found);
        }
        exponent *= 2;
    }
    Err(Error::unsupported(
        "factoring this polynomial, because the knapsack method of van Hoeij found no answer",
    ))
}

/// The first exponent a to try, as in FLINT: p^a has 2.5 bits for each of the r factors more than
/// the smaller of the bounds for the first and the last coefficient, and half the bits of the degree.
fn first_exponent(bounds: &mut Bounds, count: usize, p: &Integer) -> Result<u64> {
    let length = bounds.f.len();
    let least = bounds.get(0)?.bits().min(bounds.get(length - 2)?.bits());
    let wanted = &Integer::ONE << ((5 * count).div_ceil(2) + least + bits(length) / 2);
    let (mut power, mut exponent) = (p.clone(), 1);
    while power < wanted {
        power = &power * p;
        exponent += 1;
    }
    Ok(exponent)
}

/// The number of bits of n.
fn bits(n: usize) -> usize {
    (usize::BITS - n.leading_zeros()) as usize
}

/// The number from -m/2 to m/2 that is x modulo m.
fn symmetric(x: &Integer, m: &Integer) -> Integer {
    let (_, low) = x.div_rem(m).unwrap_or_default();
    if low > (m >> 1) { low - m } else { low }
}

impl Lattice {
    /// The lattice of all integer vectors with `count` entries. The weight is that of FLINT.
    fn new(count: usize) -> Lattice {
        let weight = bits(count.max(20));
        let unit = |i: usize| -> Vec<Integer> {
            (0..count)
                .map(|j| if i == j { &Integer::ONE << weight } else { Integer::ZERO })
                .collect()
        };
        let bound = &Integer::from(count) << (2 * weight);
        Lattice { rows: (0..count).map(unit).collect(), count, weight, bound }
    }

    /// The sets of equal columns among the first `count`, or nothing when there are more of them
    /// than rows, so that they can't be the sets of the irreducible factors yet.
    fn sets(&self) -> Option<Vec<Vec<usize>>> {
        let mut sets: Vec<(Vec<&Integer>, Vec<usize>)> = Vec::new();
        for i in 0..self.count {
            let column: Vec<&Integer> = self.rows.iter().map(|row| &row[i]).collect();
            match sets.iter().position(|(other, _)| *other == column) {
                Some(at) => sets[at].1.push(i),
                None if sets.len() < self.rows.len() => sets.push((column, vec![i])),
                None => return None,
            }
        }
        Some(sets.into_iter().map(|(_, set)| set).collect())
    }

    /// Adds a column of numbers c_i from -P/2 to P/2, such that the sum of the c_i of each
    /// irreducible factor h is coefficient n of (f / h) h' modulo P, which is at most `size`. Then
    /// the rows are reduced. Tells whether it did, since a column is left out when P is too small for
    /// it to say much.
    fn add(
        &mut self,
        column: &[Integer],
        size: &Integer,
        modulus: &Integer,
        degree: usize,
        limits: &Limits,
    ) -> Result<bool> {
        let Some((scaled, top, noise)) = self.scale(column, size, modulus, degree) else {
            return Ok(false);
        };
        self.bound = &self.bound + &(&noise * &noise);
        let matrix = self.extended(&scaled, &top)?;
        let parameters = Parameters::new(Fraction::new(3, 4)?, Fraction::new(81, 100)?)?;
        let (reduced, kept) = lll_with_removal(&matrix, &self.bound, &parameters, limits)?;
        let rows = (0..kept).map(|i| reduced.row(i).to_vec());
        self.rows = rows.filter(|row| row.iter().any(|x| !x.is_zero())).collect();
        Ok(true)
    }
}

impl Lattice {
    /// The bits of `size` times the root of the degree, if P is large enough for a column whose sums
    /// for the irreducible factors are at most `size`. By the test of FLINT, P / 2^(1.5 r), with r at
    /// least 20, has to be above r + 1 times that.
    fn fits(&self, size: &Integer, modulus: &Integer, degree: usize) -> Option<usize> {
        let exp = (size * &Integer::from(degree.isqrt())).bits();
        let room = modulus.bits().checked_sub(3 * self.count.max(20) / 2)?;
        (room >= exp + bits(self.count + 1)).then_some(exp)
    }

    /// The column and P divided by 2^k and rounded, and a bound of the entry of each irreducible
    /// factor in the new column. P / 2^k has 1.5 r bits and the weight. Nothing comes when P is too
    /// small for the column, or when, as FLINT asks too, the sum of the column for no row has 0.973 r
    /// bits more than `size` times the root of the degree.
    fn scale(
        &self,
        column: &[Integer],
        size: &Integer,
        modulus: &Integer,
        degree: usize,
    ) -> Option<(Vec<Integer>, Integer, Integer)> {
        let exp = self.fits(size, modulus, degree)?;
        let k = (modulus.bits() - 3 * self.count.max(20) / 2).checked_sub(self.weight)?;
        if !self.tells(column, modulus, exp) {
            return None;
        }
        let round =
            |x: &Integer| if k == 0 { x.clone() } else { &(x + &(&Integer::ONE << (k - 1))) >> k };
        // A factor h with s of the g_i has the entry (e + m R - the sum of the rounding errors of its
        // c_i) / 2^k, for coefficient e of (f / h) h', some m with |m| < (s + 1) / 2, since |e| < P / 2,
        // and the rounding error R of P. Each error is at most 2^(k - 1).
        let ceiling = &(size + &(&(&Integer::ONE << k) - &Integer::ONE)) >> k;
        let noise = ceiling + Integer::from((3 * self.count + 4) / 4);
        Some((column.iter().map(round).collect(), round(modulus), noise))
    }

    /// Whether the sum of the column for some row, modulo P, has at least 0.973 r + exp bits, as
    /// FLINT asks of a column before it reduces the rows.
    fn tells(&self, column: &[Integer], modulus: &Integer, exp: usize) -> bool {
        let need = (973 * self.count.max(20)).saturating_sub(100) / 1000 + exp;
        let sum = |row: &Vec<Integer>| &Integer::dot(&row[..self.count], column) >> self.weight;
        self.rows.iter().any(|row| symmetric(&sum(row), modulus).bits() >= need)
    }

    /// The rows with an entry for the new column, after a row with only `top` in it.
    fn extended(&self, scaled: &[Integer], top: &Integer) -> Result<Matrix<Integer>> {
        let width = self.rows.first().map_or(self.count, Vec::len) + 1;
        let mut entries = vec![Integer::ZERO; width - 1];
        entries.push(top.clone());
        for row in &self.rows {
            let sum = &Integer::dot(&row[..self.count], scaled) >> self.weight;
            entries.extend(row.iter().cloned());
            entries.push(symmetric(&sum, top));
        }
        Matrix::new(self.rows.len() + 1, width, entries)
    }
}

impl Work<'_> {
    /// Adds the columns for the coefficients of the (f / g_i) g_i' from both ends inwards, and gives
    /// the irreducible factors as soon as the lattice shows them. The bounds grow towards the middle,
    /// so each end stops at the first column that P is too small for.
    fn add_columns(
        &self,
        lattice: &mut Lattice,
        bounds: &mut Bounds,
        limits: &Limits,
    ) -> Result<Option<Vec<Poly<Integers>>>> {
        let degree = self.f.len() - 1;
        let (mut columns, mut open) = ([Vec::new(), Vec::new()], [true, true]);
        for i in 0..degree {
            // Column i / 2 from the bottom, or from the top.
            let n = if i % 2 == 0 { i / 2 } else { degree - 1 - i / 2 };
            let size = bounds.get(n)?;
            open[i % 2] &= lattice.fits(size, self.modulus, degree).is_some();
            if !open[i % 2] {
                continue;
            }
            limits.check()?;
            let column = self.column(&mut columns, i, limits)?;
            if lattice.add(column, size, self.modulus, degree, limits)?
                && let Some(found) = self.solve(lattice, limits)?
            {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    /// Column i / 2 from the bottom for even i, else from the top. The columns of each end are worked
    /// out in batches that grow, since most are never needed.
    fn column<'c>(
        &self,
        columns: &'c mut [Vec<Vec<Integer>>; 2],
        i: usize,
        limits: &Limits,
    ) -> Result<&'c Vec<Integer>> {
        let (side, index) = (i % 2, i / 2);
        if index >= columns[side].len() {
            let mut counts = [0, 0];
            counts[side] = (2 * index).max(4).min(self.f.len() - 1);
            let [bottom, top] = self.columns(counts, limits)?;
            columns[side] = if side == 0 { bottom } else { top };
        }
        Ok(&columns[side][index])
    }

    /// The columns of the lowest and the highest coefficients of the (f / g_i) g_i', for each factor
    /// g_i one entry, from -P/2 to P/2. The highest ones come from the top down.
    fn columns(&self, counts: [usize; 2], limits: &Limits) -> Result<[Vec<Vec<Integer>>; 2]> {
        let words = self.modulus.bits() / 64 + 4;
        let _room = limits.room(self.local.len() * (counts[0] + counts[1]) * words * 8)?;
        let ends = self.local.iter().map(|g| self.ends(g, counts)).collect::<Result<Vec<_>>>()?;
        let column = |side: usize, n: usize| ends.iter().map(|end| end[side][n].clone()).collect();
        Ok([0, 1].map(|side| (0..counts[side]).map(|n| column(side, n)).collect()))
    }

    /// The lowest and the highest coefficients of (f / g) g' modulo P, for a factor g with 1 as its
    /// highest coefficient, as products of power series from either end. Since f / g is a polynomial
    /// modulo P, both series are exact. The lowest coefficient of g is a unit, as p doesn't divide f(0).
    fn ends(&self, g: &[Integer], [low, high]: [usize; 2]) -> Result<[Vec<Integer>; 2]> {
        let m = self.modulus;
        let reversed = |list: &[Integer]| -> Vec<Integer> { list.iter().rev().cloned().collect() };
        let up: Vec<Integer> = (1..g.len()).map(|b| &g[b] * &Integer::from(b)).collect();
        let bottom = series(self.f, g, &g[0].inverse_mod(m)?, low, m);
        let top = series(&reversed(self.f), &reversed(g), &Integer::ONE, high, m);
        Ok([product(&bottom, &up, low, m), product(&top, &reversed(&up), high, m)])
    }
}

/// The first `count` coefficients of the power series a / b modulo m, from -m/2 to m/2, where `unit`
/// is 1 / b_0 modulo m.
fn series(a: &[Integer], b: &[Integer], unit: &Integer, count: usize, m: &Integer) -> Vec<Integer> {
    let mut q: Vec<Integer> = Vec::with_capacity(count);
    for j in 0..count {
        let mut sum = a.get(j).cloned().unwrap_or_default();
        for i in 1..=j.min(b.len() - 1) {
            sum -= &q[j - i] * &b[i];
        }
        q.push(symmetric(&(&sum * unit), m));
    }
    q
}

/// The first `count` coefficients of the product of the power series a and c, modulo m, from -m/2
/// to m/2.
fn product(a: &[Integer], c: &[Integer], count: usize, m: &Integer) -> Vec<Integer> {
    let each = |n: usize| {
        let terms = (0..c.len().min(n + 1)).filter(|&b| n - b < a.len());
        symmetric(&terms.fold(Integer::ZERO, |sum, b| sum + &a[n - b] * &c[b]), m)
    };
    (0..count).map(each).collect()
}

impl Work<'_> {
    /// The irreducible factors, if the sets of equal columns of the lattice give them.
    fn solve(&self, lattice: &Lattice, limits: &Limits) -> Result<Option<Vec<Poly<Integers>>>> {
        if lattice.rows.is_empty() {
            return Err(Error::unsupported(
                "a lattice without the factors in it, which is a fault",
            ));
        }
        let Some(sets) = lattice.sets() else { return Ok(None) };
        if sets.len() == 1 {
            return Ok(Some(vec![self.f.clone()]));
        }
        let each = sets.iter().map(|set| self.candidate(set, limits));
        let mut candidates = each.collect::<Result<Vec<_>>>()?;
        candidates.sort_by_key(Vec::len);
        let (ring, mut rest) = (PolyRing::new(ZZ, "x"), self.f.clone());
        for g in &candidates[..candidates.len() - 1] {
            let Some(quotient) = divide(&ring, &rest, g, limits)? else { return Ok(None) };
            rest = quotient;
        }
        candidates.pop();
        candidates.push(rest);
        Ok(Some(candidates))
    }

    /// The primitive part of c times the product of the factors modulo P of a set, from -P/2 to P/2,
    /// for the highest coefficient c of f.
    fn candidate(&self, set: &[usize], limits: &Limits) -> Result<Poly<Integers>> {
        let residues = PolyRing::new(LongResiduesModN::new(self.modulus.clone())?, "x");
        let mut product = vec![residues.base().integer(&self.f[self.f.len() - 1])];
        for &i in set {
            product = residues.multiply(&product, &self.local[i], limits)?;
        }
        let product: Vec<Integer> = product.iter().map(|c| symmetric(c, self.modulus)).collect();
        Ok(PolyRing::new(ZZ, "x").primitive_part(&product).1)
    }
}

/// f / g, if g divides f.
fn divide(
    ring: &PolyRing<Integers>,
    f: &[Integer],
    g: &[Integer],
    limits: &Limits,
) -> Result<Option<Poly<Integers>>> {
    if g.len() > f.len() || g[0].is_zero() || f[0].checked_quotient(&g[0]).is_none() {
        return Ok(None);
    }
    match ring.divide_exactly(f, g, limits) {
        Err(Error::NotInvertible(_)) => Ok(None),
        other => other.map(Some),
    }
}

impl Bounds<'_> {
    /// The bound for coefficient n.
    fn get(&mut self, n: usize) -> Result<&Integer> {
        let bound = match self.known[n].take() {
            Some(bound) => bound,
            None => cld_bound(self.f, n)?,
        };
        Ok(self.known[n].insert(bound))
    }
}

/// A bound of coefficient n of (f / h) h' for every factor h of f over the integers, for f with
/// f(0) != 0 (Hart, van Hoeij and Novocin).
///
/// (f / h) h' is the sum of f / (x - z) over the roots z of h, and coefficient n of f / (x - z) is the
/// sum of f_i z^(i - n - 1) over i > n, or, since f(z) = 0, minus that sum over i <= n. With |f_i| for
/// f_i and t for |z|, the first sum grows with t and the second shrinks, so for any t > 0 one of them
/// at |z| is at most the larger of them at t. The degree of f times that is the bound. The t used is
/// near the one where both sums are equal, which makes the bound nearly as small as it can be.
pub(crate) fn cld_bound(f: &[Integer], n: usize) -> Result<Integer> {
    let sizes: Vec<Integer> = f.iter().map(Integer::abs).collect();
    let (low, high) = sizes.split_at(n + 1);
    // With low[m] = |f_(n - m)|, the second sum is the sum of low[m] t^-(m + 1).
    let low: Vec<Integer> = low.iter().rev().cloned().collect();
    let (a, b) = balance(&low, high);
    let degree = Integer::from(f.len() - 1);
    let first = ceiling_of_sum(high, (&a, &b), (&degree, &Integer::ONE))?;
    let second = ceiling_of_sum(&low, (&b, &a), (&(&degree * &b), &a))?;
    Ok(first.max(second))
}

/// The least integer at or above x / y times the sum of c_m (p / q)^m, for p, q, y above zero.
fn ceiling_of_sum(
    c: &[Integer],
    (p, q): (&Integer, &Integer),
    (x, y): (&Integer, &Integer),
) -> Result<Integer> {
    let (mut sum, mut power) = (Integer::ZERO, Integer::ONE);
    for (i, term) in c.iter().rev().enumerate() {
        if i > 0 {
            power = &power * q;
        }
        sum = &(&sum * p) + &(term * &power);
    }
    let (quotient, rest) = (&sum * x).div_rem(&(&power * y))?;
    Ok(if rest.is_zero() { quotient } else { quotient + 1 })
}

/// A t = a / b near where the two sums of [`cld_bound`] are equal. It is found in doubles from the
/// largest term of each sum, since it only has to be near.
fn balance(low: &[Integer], high: &[Integer]) -> (Integer, Integer) {
    let (low, high) = (logarithms(low), logarithms(high));
    let largest = |terms: &[(f64, f64)], slope: f64| {
        terms.iter().map(|(m, size)| size + m * slope).fold(f64::NEG_INFINITY, f64::max)
    };
    let reach = 2.0 + low.iter().chain(&high).map(|(_, size)| size.abs()).fold(0.0, f64::max);
    let (mut below, mut above) = (-reach, reach);
    for _ in 0..40 {
        let s = (below + above) / 2.0;
        if largest(&low, -s) - s > largest(&high, s) {
            below = s;
        } else {
            above = s;
        }
    }
    ratio((below + above) / 2.0)
}

/// The pairs (m, log2 |c_m|) for the c_m that aren't zero.
fn logarithms(c: &[Integer]) -> Vec<(f64, f64)> {
    let each = |(m, x): (usize, &Integer)| {
        let (mantissa, exponent) = x.to_f64_parts();
        (m as f64, mantissa.log2() + exponent as f64)
    };
    c.iter().enumerate().filter(|(_, x)| !x.is_zero()).map(each).collect()
}

/// a / b near 2^s, with 20 bits after the point.
fn ratio(s: f64) -> (Integer, Integer) {
    let whole = s.abs().floor();
    let part = ((s.abs() - whole).exp2() * f64::from(1 << 20)).round() as u64;
    let near = &Integer::from(part) << (whole as usize);
    let unit = Integer::from(1u64 << 20);
    if s < 0.0 { (unit, near) } else { (near, unit) }
}
