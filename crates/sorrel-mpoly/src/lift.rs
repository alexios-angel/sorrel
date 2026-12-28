//! Hensel lifting in several variables modulo a prime, on dense arrays.
//!
//! The polynomial is moved so that the point of its image in one variable is 0. Then its factors grow
//! one variable at a time: each power of the new variable comes from the partial fractions of what is
//! still missing (Wang, "An improved multivariate polynomial factoring algorithm", 1978).
//!
//! Ported from FLINT 3.6.0, `src/fmpz_mpoly_factor/mpoly_hlift.c` and
//! `src/fmpz_mpoly_factor/mpoly_pfrac.c`:
//!
//! ```text
//! Copyright (C) 2020 Daniel Schultz
//! ```
//!
//! FLINT is under the GNU LGPL, version 3 or later. What was changed: FLINT works on sparse polynomials
//! over the integers, and here everything is a dense array of remainders modulo one prime, cut off
//! above the degrees of the polynomial that is factored; the integers come from several primes
//! afterwards. The partial products that are kept from one power to the next, and the partial
//! fractions by recursion over the variables, are FLINT's.

use sorrel_base::{Error, Limits, Result};
use sorrel_poly::field_extended_gcd;
use sorrel_ring::{PrimeField, Ring};

/// The largest dense array, in entries, that a factorisation may use.
pub(crate) const LARGEST: usize = 1 << 26;

/// Where the coefficients of a polynomial in x, y_1, ..., y_k stand in a dense array, with the exponent
/// of x changing fastest.
///
/// Every polynomial here is cut off above the degrees of the polynomial that is factored. These form a
/// ring, since a term above a bound stays above it in every product, and the true factors and all their
/// partial products are in it.
pub(crate) struct Shape {
    /// One more than the largest exponent of each variable, x first.
    pub(crate) sizes: Vec<usize>,
    /// A polynomial in the first `v` variables takes `steps[v]` entries, so `steps[0]` is 1.
    pub(crate) steps: Vec<usize>,
}

impl Shape {
    /// The shape for these degrees, x first, or an error if an array would have more than 2^26 entries.
    pub(crate) fn new(degrees: &[usize]) -> Result<Shape> {
        let (mut sizes, mut steps) = (Vec::new(), vec![1]);
        for degree in degrees {
            let size = degree.saturating_add(1);
            let Some(next) = size.checked_mul(steps[steps.len() - 1]).filter(|&n| n <= LARGEST)
            else {
                let why = "factoring a polynomial whose dense form has more than 2^26 coefficients";
                return Err(Error::unsupported(why));
            };
            sizes.push(size);
            steps.push(next);
        }
        Ok(Shape { sizes, steps })
    }

    /// How many variables there are.
    pub(crate) fn count(&self) -> usize {
        self.sizes.len()
    }

    /// All entries of a polynomial in every variable.
    pub(crate) fn length(&self) -> usize {
        self.steps[self.count()]
    }

    /// The coefficient of the `t`-th power of the last variable of a polynomial in `v` variables.
    fn slice<'a>(&self, f: &'a [u64], v: usize, t: usize) -> &'a [u64] {
        let step = self.steps[v - 1];
        &f[t * step..(t + 1) * step]
    }

    /// `sum += a b`, or `sum -= a b` when `minus` is set, for polynomials in `v` variables.
    fn add_product(
        &self,
        field: &PrimeField,
        sum: &mut [u64],
        ab: [&[u64]; 2],
        v: usize,
        minus: bool,
    ) {
        let [a, b] = ab;
        if v == 1 {
            return add_line_product(field, sum, a, b, minus);
        }
        let (step, size) = (self.steps[v - 1], self.sizes[v - 1]);
        let right = nonzero_slices(b, step);
        for i in nonzero_slices(a, step) {
            for &j in right.iter().take_while(|&&k| i + k < size) {
                let to = &mut sum[(i + j) * step..(i + j + 1) * step];
                let factors = [self.slice(a, v, i), self.slice(b, v, j)];
                self.add_product(field, to, factors, v - 1, minus);
            }
        }
    }

    /// `sum += c` or `sum -= c`, where c is the coefficient of the `t`-th power of the last variable in
    /// the product of two polynomials in `v` variables. The first may stop after fewer coefficients.
    fn add_slice_of_product(
        &self,
        field: &PrimeField,
        sum: &mut [u64],
        ab: [&[u64]; 2],
        vt: [usize; 2],
        minus: bool,
    ) {
        let ([a, b], [v, t]) = (ab, vt);
        for i in nonzero_slices(a, self.steps[v - 1]).into_iter().take_while(|&i| i <= t) {
            let right = self.slice(b, v, t - i);
            if right.iter().any(|&x| x != 0) {
                self.add_product(field, sum, [self.slice(a, v, i), right], v - 1, minus);
            }
        }
    }

    /// Replaces each power y^t of the `i`-th variable by (y + a)^t, in a polynomial in all variables.
    pub(crate) fn shift(&self, field: &PrimeField, f: &mut [u64], i: usize, a: u64) {
        let (step, size) = (self.steps[i], self.sizes[i]);
        for block in f.chunks_exact_mut(step * size) {
            (0..step).for_each(|start| shift_line(field, block, [start, step, size], a));
        }
    }
}

/// `sum += a b` or `sum -= a b` for polynomials in x, cut off at the length of `sum`.
fn add_line_product(field: &PrimeField, sum: &mut [u64], a: &[u64], b: &[u64], minus: bool) {
    for (i, x) in a.iter().enumerate().filter(|(_, x)| **x != 0) {
        let factor = if minus { field.negate(x) } else { *x };
        let width = sum.len() - i;
        field.add_multiple(&mut sum[i..], &factor, &b[..width]);
    }
}

/// Which coefficients of the last variable are not 0, when each takes `step` entries.
fn nonzero_slices(f: &[u64], step: usize) -> Vec<usize> {
    let slices = f.chunks_exact(step).enumerate();
    slices.filter(|(_, slice)| slice.iter().any(|&x| x != 0)).map(|(t, _)| t).collect()
}

/// The highest power of the last variable that is there, or 0.
fn top(f: &[u64], step: usize) -> usize {
    nonzero_slices(f, step).last().copied().unwrap_or(0)
}

/// Whether all entries are 0.
fn is_zero(f: &[u64]) -> bool {
    f.iter().all(|&x| x == 0)
}

/// The Taylor shift of the coefficients at `start`, `start + step`, ...: c_0 + c_1 y + ... becomes
/// c_0 + c_1 (y + a) + ..., by Horner's rule once for each coefficient.
fn shift_line(field: &PrimeField, f: &mut [u64], line: [usize; 3], a: u64) {
    let [start, step, size] = line;
    for i in 0..size.saturating_sub(1) {
        for j in (i..size - 1).rev() {
            let next = field.mul(&f[start + (j + 1) * step], &a);
            f[start + j * step] = field.add(&f[start + j * step], &next);
        }
    }
}

/// What it takes to split a polynomial into partial fractions over the factors: the `d_i` with
/// sum_i d_i prod_{l != i} F_l = t and deg_x d_i < deg_x F_i, in any number of variables.
pub(crate) struct Fractions {
    /// The factors in x alone, without zeros at the top.
    lines: Vec<Vec<u64>>,
    /// The inverse of the highest coefficient of each.
    units: Vec<u64>,
    /// The `s_i` with sum_i s_i prod_{l != i} u_l = 1.
    inverses: Vec<Vec<u64>>,
    /// For 2, 3, ... variables: the products of all factors but one, and their degrees in the last
    /// variable.
    others: Vec<(Vec<Vec<u64>>, Vec<usize>)>,
}

impl Fractions {
    /// The partial fractions over factors in x, or None when two of them have a common factor modulo
    /// the prime.
    pub(crate) fn new(
        field: &PrimeField,
        factors: &[Vec<u64>],
        limits: &Limits,
    ) -> Result<Option<Fractions>> {
        let lines: Vec<Vec<u64>> = factors.iter().map(|f| trimmed(f)).collect();
        let mut inverses = Vec::new();
        for (i, line) in lines.iter().enumerate() {
            let mut others = vec![1];
            for other in lines.iter().enumerate().filter(|(l, _)| *l != i) {
                others = field.mul_polys(&others, other.1, limits)?;
            }
            let [common, s, _] = field_extended_gcd(field, &others, line, limits)?;
            if common.len() != 1 || line.len() < 2 {
                return Ok(None);
            }
            inverses.push(s);
        }
        let units = lines.iter().map(|f| field.inverse(&f[f.len() - 1])).collect::<Result<_>>()?;
        Ok(Some(Fractions { lines, units, inverses, others: Vec::new() }))
    }

    /// Adds the products of all factors but one, for factors in the first `v` variables.
    fn add_level(&mut self, shape: &Shape, field: &PrimeField, factors: &[Vec<u64>], v: usize) {
        let mut products = Vec::new();
        for i in 0..factors.len() {
            let mut others = factors.iter().enumerate().filter(|(l, _)| *l != i).map(|(_, f)| f);
            let mut product = others.next().cloned().unwrap_or_default();
            for other in others {
                let mut next = vec![0; product.len()];
                shape.add_product(field, &mut next, [&product, other], v, false);
                product = next;
            }
            products.push(product);
        }
        let degrees = products.iter().map(|f| top(f, shape.steps[v - 1])).collect();
        self.others.push((products, degrees));
    }

    /// The `d_i` for a polynomial `t` in `v` variables, or None when there are none whose degrees in each
    /// variable stay within the shape.
    fn solve(
        &self,
        shape: &Shape,
        field: &PrimeField,
        tv: (&[u64], usize),
        limits: &Limits,
    ) -> Result<Option<Vec<Vec<u64>>>> {
        let (t, v) = tv;
        if v == 1 {
            return self.solve_line(field, t, limits).map(Some);
        }
        let mut deltas = vec![vec![0; shape.steps[v]]; self.lines.len()];
        for k in 0..shape.sizes[v - 1] {
            limits.check()?;
            let rest = self.rest(shape, field, (t, v, k), &deltas);
            if is_zero(&rest) {
                continue;
            }
            let Some(parts) = self.solve(shape, field, (&rest, v - 1), limits)? else {
                return Ok(None);
            };
            if !self.put(shape, &mut deltas, parts, [v, k]) {
                return Ok(None);
            }
        }
        Ok(Some(deltas))
    }

    /// The coefficient of the `k`-th power of the last variable in `t`, a polynomial in `v` variables,
    /// less what the coefficients of the lower powers in the `d_i` give to it.
    fn rest(
        &self,
        shape: &Shape,
        field: &PrimeField,
        tvk: (&[u64], usize, usize),
        deltas: &[Vec<u64>],
    ) -> Vec<u64> {
        let (t, v, k) = tvk;
        let step = shape.steps[v - 1];
        let mut rest = t[k * step..(k + 1) * step].to_vec();
        for (delta, other) in deltas.iter().zip(&self.others[v - 2].0) {
            let known = [&delta[..k * step], &other[..]];
            shape.add_slice_of_product(field, &mut rest, known, [v, k], true);
        }
        rest
    }

    /// Puts the parts in as the coefficients of the `k`-th power of the last variable in the `d_i`, and
    /// says whether their products with the other factors stay within the shape. The true `d_i` do,
    /// since the factors of the polynomial do.
    fn put(
        &self,
        shape: &Shape,
        deltas: &mut [Vec<u64>],
        parts: Vec<Vec<u64>>,
        vk: [usize; 2],
    ) -> bool {
        let [v, k] = vk;
        let (step, size) = (shape.steps[v - 1], shape.sizes[v - 1]);
        for ((delta, part), degree) in deltas.iter_mut().zip(parts).zip(&self.others[v - 2].1) {
            if !is_zero(&part) && k + degree >= size {
                return false;
            }
            delta[k * step..(k + 1) * step].copy_from_slice(&part);
        }
        true
    }

    /// The `d_i` for a polynomial `t` in x: the remainders of t s_i by u_i.
    fn solve_line(&self, field: &PrimeField, t: &[u64], limits: &Limits) -> Result<Vec<Vec<u64>>> {
        let mut deltas = Vec::new();
        for ((line, unit), inverse) in self.lines.iter().zip(&self.units).zip(&self.inverses) {
            let product = field.mul_polys(t, inverse, limits)?;
            let [_, mut rest] = field.div_polys(&product, line, unit, limits)?;
            rest.resize(t.len(), 0);
            deltas.push(rest);
        }
        Ok(deltas)
    }
}

/// A polynomial in x without zeros at the top.
fn trimmed(f: &[u64]) -> Vec<u64> {
    let length = f.iter().rposition(|&x| x != 0).map_or(0, |i| i + 1);
    f[..length].to_vec()
}

/// Factors of a polynomial modulo the prime, grown from factors of its image in x.
pub(crate) struct Lifting<'a> {
    pub(crate) shape: &'a Shape,
    pub(crate) field: &'a PrimeField,
    pub(crate) limits: &'a Limits,
}

impl Lifting<'_> {
    /// The factors of `f`, a polynomial in all variables, whose values at y = 0 are `starts` and whose
    /// coefficients of the highest powers of x are those in `leading`, or None when there are none.
    pub(crate) fn lift(
        &self,
        f: &[u64],
        starts: Vec<Vec<u64>>,
        leading: &[Vec<u64>],
        mut fractions: Fractions,
    ) -> Result<Option<Vec<Vec<u64>>>> {
        let degrees: Vec<usize> =
            starts.iter().map(|u| trimmed(u).len().saturating_sub(1)).collect();
        let mut factors = starts;
        for m in 1..self.shape.count() {
            if m >= 2 {
                fractions.add_level(self.shape, self.field, &factors, m);
            }
            let start = self.with_leading(&factors, leading, &degrees, m + 1);
            let image = &f[..self.shape.steps[m + 1]];
            let Some(next) = self.variable(image, start, &fractions, m)? else {
                return Ok(None);
            };
            factors = next;
        }
        Ok(Some(factors))
    }

    /// The factors as polynomials in the first `v` variables, with the given highest coefficients of x.
    fn with_leading(
        &self,
        factors: &[Vec<u64>],
        leading: &[Vec<u64>],
        degrees: &[usize],
        v: usize,
    ) -> Vec<Vec<u64>> {
        let (width, length) = (self.shape.sizes[0], self.shape.steps[v]);
        let mut out = Vec::new();
        for ((f, lead), &n) in factors.iter().zip(leading).zip(degrees) {
            let mut g = f.clone();
            g.resize(length, 0);
            (n..length).step_by(width).for_each(|at| g[at] = lead[at]);
            out.push(g);
        }
        out
    }

    /// Factors of `f` in the first m + 1 variables from factors that are right in the first m, which
    /// already have all their highest coefficients of x.
    fn variable(
        &self,
        f: &[u64],
        mut factors: Vec<Vec<u64>>,
        fractions: &Fractions,
        m: usize,
    ) -> Result<Option<Vec<Vec<u64>>>> {
        let (step, size) = (self.shape.steps[m], self.shape.sizes[m]);
        let mut partial = self.partial_products(&factors, m);
        let mut tops: Vec<usize> = factors.iter().map(|g| top(g, step)).collect();
        for t in 1..size {
            self.limits.check()?;
            self.extend(&factors, &mut partial, m, t);
            let mut rest = f[t * step..(t + 1) * step].to_vec();
            let known = [&factors[0][..], &partial[0][..]];
            self.shape.add_slice_of_product(self.field, &mut rest, known, [m + 1, t], true);
            if is_zero(&rest) {
                continue;
            }
            let Some(deltas) = fractions.solve(self.shape, self.field, (&rest, m), self.limits)?
            else {
                return Ok(None);
            };
            self.correct([&mut factors, &mut partial], &deltas, m, t);
            let grown = tops.iter_mut().zip(&deltas).filter(|(_, delta)| !is_zero(delta));
            grown.for_each(|(top, _)| *top = (*top).max(t));
            if tops.iter().sum::<usize>() >= size {
                return Ok(None);
            }
        }
        Ok(Some(factors))
    }

    /// The products F_{k+1} ... F_r for k = 0, ..., r - 2, of which only the constant coefficient in the
    /// new variable is known yet. The last one is a copy of F_r.
    fn partial_products(&self, factors: &[Vec<u64>], m: usize) -> Vec<Vec<u64>> {
        let r = factors.len();
        let mut partial = vec![vec![0; factors[0].len()]; r - 1];
        partial[r - 2].clone_from(&factors[r - 1]);
        for k in (0..r - 2).rev() {
            let step = self.shape.steps[m];
            let (low, high) = partial.split_at_mut(k + 1);
            let pair = [&factors[k + 1][..step], &high[0][..step]];
            self.shape.add_product(self.field, &mut low[k][..step], pair, m, false);
        }
        partial
    }

    /// Computes the coefficient of the `t`-th power of the new variable in the partial products, from
    /// the factors as they are.
    fn extend(&self, factors: &[Vec<u64>], partial: &mut [Vec<u64>], m: usize, t: usize) {
        let step = self.shape.steps[m];
        for k in (0..partial.len() - 1).rev() {
            let (low, high) = partial.split_at_mut(k + 1);
            let to = &mut low[k][t * step..(t + 1) * step];
            let pair = [&factors[k + 1][..], &high[0][..]];
            self.shape.add_slice_of_product(self.field, to, pair, [m + 1, t], false);
        }
    }

    /// Adds the corrections d_i to the `t`-th coefficients of the factors, and what they change to those
    /// of the partial products. Only the products with the constant coefficients change them.
    fn correct(&self, both: [&mut Vec<Vec<u64>>; 2], deltas: &[Vec<u64>], m: usize, t: usize) {
        let [factors, partial] = both;
        let (step, r) = (self.shape.steps[m], factors.len());
        for (f, delta) in factors.iter_mut().zip(deltas) {
            add_into(self.field, &mut f[t * step..(t + 1) * step], delta);
        }
        add_into(self.field, &mut partial[r - 2][t * step..(t + 1) * step], &deltas[r - 1]);
        let mut change = deltas[r - 1].clone();
        for k in (0..r - 2).rev() {
            let mut next = vec![0; step];
            let pairs = [
                [&factors[k + 1][..step], &change[..]],
                [&deltas[k + 1][..], &partial[k + 1][..step]],
            ];
            pairs
                .iter()
                .for_each(|&pair| self.shape.add_product(self.field, &mut next, pair, m, false));
            add_into(self.field, &mut partial[k][t * step..(t + 1) * step], &next);
            change = next;
        }
    }
}

/// `sum += a`, entry by entry.
fn add_into(field: &PrimeField, sum: &mut [u64], a: &[u64]) {
    sum.iter_mut().zip(a).for_each(|(s, x)| *s = field.add(s, x));
}
