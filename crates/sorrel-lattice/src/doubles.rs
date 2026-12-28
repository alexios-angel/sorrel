//! Reduction in doubles, by the L² algorithm of Nguyen and Stehlé, "An LLL algorithm with quadratic
//! complexity", 2009, in the way of FLINT's `fmpz_lll_d`.
//!
//! Ported from FLINT 3.6.0, `src/fmpz_lll/lll_d.c` and `src/fmpz_lll/lll_check_babai.c`:
//!
//! ```text
//! Copyright (C) 2009, 2010 William Hart
//! Copyright (C) 2009, 2010 Andy Novocin
//! Copyright (C) 2014 Abhinav Baid
//! Copyright (C) 2025 Fredrik Johansson
//! ```
//!
//! FLINT is under the GNU LGPL, version 3 or later. What was changed: the products of two rows are
//! kept by the rows themselves instead of by their places, so a row that moves takes them along.
//! Products that lose most of their bits to cancellation are computed with exact integers at once,
//! which FLINT does only after a failure. Each row knows how many of its columns can be other than
//! zero, instead of FLINT's shift for the whole matrix. Nothing here is trusted: a failure is said, and
//! every result is proven afterwards.

use crate::float::{approximate, dot, nearest, scaled, times_power_of_two};
use crate::lll::{Basis, Parameters};
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;

/// A product of doubles with less than 2^-35 of the length of its factors may have lost too many
/// bits, so then it is computed exactly (as in FLINT's `fmpz_lll_heuristic_dot`).
const CANCELLED: f64 = 1.0 / (1u128 << 70) as f64;

/// After so many rounds of size reduction of one row, each round has to make its coefficients shorter
/// by at least `PROGRESS` bits, or doubles are not precise enough.
const ROUNDS: usize = 20;
const PROGRESS: i64 = 5;

/// Reduces the rows in doubles, with stricter parameters than those that are asked for, so that the
/// result can be proven. Rows whose Gram-Schmidt vector is longer than the bound are left out at the
/// end. Says how many rows are kept, or nothing if doubles were not precise enough. The basis stays
/// a basis of the same lattice in either case.
pub(crate) fn reduce(
    basis: &mut Basis,
    parameters: &Parameters,
    bound: Option<&Integer>,
    limits: &Limits,
) -> Result<Option<usize>> {
    let d = basis.rows.len();
    if d == 0 {
        return Ok(Some(0));
    }
    let _room = limits.room(3 * d * d * size_of::<f64>())?;
    let mut reduction = Reduction::new(basis, parameters, limits);
    if !reduction.run(parameters.delta().to_f64(), bound)? {
        return Ok(None);
    }
    Ok(Some(reduction.kept(bound)))
}

/// The state of a reduction. The rows before place `zeros` are zero, and only the rows before place
/// `active` take part, because the rows after them are left out.
struct Reduction<'a> {
    basis: &'a mut Basis,
    /// Each row times 2^-exponent in doubles, its exponent, how many of its first columns may be
    /// other than zero, and its squared length in doubles.
    approximations: Vec<Vec<f64>>,
    exponents: Vec<i64>,
    extents: Vec<usize>,
    norms: Vec<f64>,
    /// Which row is at each place, and the products of the rows by those numbers, NaN if not known.
    ids: Vec<usize>,
    products: Vec<f64>,
    /// The Gram-Schmidt data in the scale of each row: r[i][j] = <b_i, b*_j> and
    /// mu[i][j] = r[i][j] / r[j][j], and the squared lengths s[j] of b_k without its parts along the
    /// b*_l for l < j, for the row k that is being reduced.
    r: Vec<Vec<f64>>,
    mu: Vec<Vec<f64>>,
    s: Vec<f64>,
    /// From which place on the Gram-Schmidt data of each row is out of date.
    alpha: Vec<usize>,
    zeros: usize,
    active: usize,
    /// The stricter parameters: (delta + 1) / 2 and (eta + 1/2) / 2.
    lovasz: f64,
    size: f64,
    limits: &'a Limits,
}

impl<'a> Reduction<'a> {
    fn new(basis: &'a mut Basis, parameters: &Parameters, limits: &'a Limits) -> Reduction<'a> {
        let d = basis.rows.len();
        let mut approximations = vec![Vec::new(); d];
        let exponents =
            (0..d).map(|i| approximate(&basis.rows[i], &mut approximations[i])).collect();
        let extents: Vec<usize> = basis.rows.iter().map(|row| extent(row)).collect();
        let norms = (0..d).map(|i| self_product(&approximations[i], extents[i])).collect();
        Reduction {
            basis,
            approximations,
            exponents,
            extents,
            norms,
            ids: (0..d).collect(),
            products: vec![f64::NAN; d * d],
            r: vec![vec![0.0; d]; d],
            mu: vec![vec![0.0; d]; d],
            s: vec![0.0; d],
            alpha: vec![0; d],
            zeros: 0,
            active: d,
            lovasz: f64::midpoint(parameters.delta().to_f64(), 1.0),
            size: f64::midpoint(parameters.eta().to_f64(), 0.5),
            limits,
        }
    }

    /// The main loop: the rows before place k are reduced. Says false if doubles failed.
    fn run(&mut self, delta: f64, bound: Option<&Integer>) -> Result<bool> {
        let limit = self.iteration_limit(delta);
        let mut k = self.start();
        let mut progress = Progress { highest: k, new_rows: 0, next_ahead: 1 };
        let mut iterations = 0u64;
        while k < self.active {
            iterations += 1;
            if iterations > limit {
                return Ok(false);
            }
            let ahead = progress.reaches(k);
            if !self.size_reduce(k, k)? || (ahead && !self.reduce_ahead(k)?) {
                return Ok(false);
            }
            self.project(k);
            let Some(next) = self.next_place(k, progress.highest, bound) else { return Ok(false) };
            k = next;
        }
        Ok(true)
    }

    /// A bound of the number of steps from the analysis of the algorithm, as FLINT has it.
    fn iteration_limit(&self, delta: f64) -> u64 {
        let d = self.active as f64;
        let most = self.exponents.iter().copied().max().unwrap_or(0) as f64;
        let steps =
            (d - 1.0) + (d - 1.0) * d * (2.0 * most + d.log2()) / (8.0 / (delta + 7.0)).log2();
        steps as u64
    }

    /// Passes over the zero rows at the start, and gives the place where the reduction begins.
    fn start(&mut self) -> usize {
        while self.zeros < self.active && self.norms[self.zeros] == 0.0 {
            self.zeros += 1;
        }
        if self.zeros < self.active {
            self.r[self.zeros][self.zeros] = self.norms[self.zeros];
        }
        self.zeros + 1
    }

    /// The product of the rows at places i and j, from those that are known or computed now.
    fn product(&mut self, i: usize, j: usize) -> f64 {
        let d = self.ids.len();
        let (a, b) = (self.ids[i], self.ids[j]);
        if self.products[a * d + b].is_nan() {
            let x = self.compute_product(i, j);
            self.products[a * d + b] = x;
            self.products[b * d + a] = x;
        }
        self.products[a * d + b]
    }

    fn compute_product(&self, i: usize, j: usize) -> f64 {
        let width = self.extents[i].min(self.extents[j]);
        let sum = dot(&self.approximations[i][..width], &self.approximations[j][..width]);
        if sum * sum > self.norms[i] * self.norms[j] * CANCELLED {
            return sum;
        }
        let rows = &self.basis.rows;
        let exact = Integer::dot(&rows[i][..width], &rows[j][..width]);
        scaled(&exact, -(self.exponents[i] + self.exponents[j]))
    }

    /// Size-reduces the row at place k against the rows at places before `limit` (Babai's nearest
    /// plane). Says false if its coefficients don't get shorter, so doubles are not precise enough.
    fn size_reduce(&mut self, k: usize, limit: usize) -> Result<bool> {
        let mut start = self.alpha[k].max(self.zeros);
        let mut largest = i64::MAX;
        for round in 0.. {
            self.limits.check()?;
            self.orthogonalize(k, start, limit);
            if round >= ROUNDS && !self.shrinks(k, limit, &mut largest) {
                return Ok(false);
            }
            match self.reduce_once(k, limit)? {
                Some(true) => self.refresh(k),
                Some(false) => return Ok(true),
                None => return Ok(false),
            }
            start = self.zeros;
        }
        Ok(false)
    }

    /// The Gram-Schmidt data of the row at place k against the rows at places start..limit.
    fn orthogonalize(&mut self, k: usize, start: usize, limit: usize) {
        let zeros = self.zeros;
        for j in start..limit {
            let product = self.product(k, j);
            let sum = product - dot(&self.mu[j][zeros..j], &self.r[k][zeros..j]);
            self.r[k][j] = sum;
            self.mu[k][j] = sum / self.r[j][j];
        }
    }

    /// Whether the largest coefficient of the row at place k, in its true scale, has fewer bits by
    /// `PROGRESS` than the last time. Its exponent is kept in `largest`.
    fn shrinks(&self, k: usize, limit: usize, largest: &mut i64) -> bool {
        let exponent = |j: usize| {
            let bits = (self.mu[k][j].abs().to_bits() >> 52) as i64 - 1022;
            self.exponents[k] - self.exponents[j] + bits
        };
        let now = (self.zeros..limit).map(exponent).max().unwrap_or(i64::MIN);
        let shrinks = now <= largest.saturating_sub(PROGRESS);
        *largest = now;
        shrinks
    }

    /// One round of size reduction from the last row before `limit` back. Says whether the row
    /// changed, or nothing if a coefficient is not a number.
    fn reduce_once(&mut self, k: usize, limit: usize) -> Result<Option<bool>> {
        let mut changed = false;
        for j in (self.zeros..limit).rev() {
            let mu = self.mu[k][j];
            let shift = self.exponents[k] - self.exponents[j];
            if !mu.is_finite() {
                return Ok(None);
            }
            if times_power_of_two(mu.abs(), shift) > self.size {
                self.subtract_multiple(k, j, mu, shift)?;
                changed = true;
            }
        }
        Ok(Some(changed))
    }

    /// Subtracts from the row at place k the multiple of the row at place j that is nearest to it.
    /// The coefficient in the true scale is mu 2^shift.
    fn subtract_multiple(&mut self, k: usize, j: usize, mu: f64, shift: i64) -> Result<()> {
        let (m, power) = nearest(mu, shift);
        // The coefficients of the row change with it: mu_kl -= x mu_jl in the true scale.
        let factor = times_power_of_two(m, power - shift);
        let zeros = self.zeros;
        let (head, tail) = self.mu.split_at_mut(k);
        for (target, source) in tail[0][zeros..j].iter_mut().zip(&head[j][zeros..j]) {
            *target -= factor * source;
        }
        let x = Integer::from_f64(m)?.shift_left(power as usize, self.limits)?;
        self.basis.subtract(k, j, &x, self.extents[j]);
        self.extents[k] = self.extents[k].max(self.extents[j]);
        Ok(())
    }

    /// After the row at place k changed: its doubles, and its products that are no longer known.
    fn refresh(&mut self, k: usize) {
        self.exponents[k] = approximate(&self.basis.rows[k], &mut self.approximations[k]);
        self.norms[k] = self_product(&self.approximations[k], self.extents[k]);
        let d = self.ids.len();
        let id = self.ids[k];
        for other in 0..d {
            self.products[id * d + other] = f64::NAN;
            self.products[other * d + id] = f64::NAN;
        }
    }

    /// Size-reduces each row after place k against the rows before it.
    fn reduce_ahead(&mut self, k: usize) -> Result<bool> {
        for later in (k + 1..self.active).rev() {
            if !self.size_reduce(later, k)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The squared lengths s[j] of the row at place k without its parts along b*_l for l < j.
    fn project(&mut self, k: usize) {
        let zeros = self.zeros;
        self.s[zeros] = self.product(k, k);
        for j in zeros..k - 1 {
            self.s[j + 1] = self.s[j] - self.mu[k][j] * self.r[k][j];
        }
    }

    /// Lovász's condition with the stricter delta for the rows at places k - 1 and k.
    fn lovasz_holds(&self, k: usize, at: usize) -> bool {
        let shift = 2 * (self.exponents[k - 1] - self.exponents[at]);
        times_power_of_two(self.r[k - 1][k - 1] * self.lovasz, shift) <= self.s[k - 1]
    }

    /// Where to go on after the row at place k is size-reduced: to the next row if Lovász's condition
    /// holds, and otherwise the row moves to the first place where it holds. Nothing if doubles failed.
    fn next_place(&mut self, k: usize, highest: usize, bound: Option<&Integer>) -> Option<usize> {
        if self.lovasz_holds(k, k) {
            self.alpha[k] = k;
            self.r[k][k] = self.s[k - 1] - self.mu[k][k - 1] * self.r[k][k - 1];
            return Some(k + 1);
        }
        if k + 1 == self.active && bound.is_some_and(|bound| self.is_long(k, bound)) {
            // The last row is left out, and the rows before it are reduced.
            self.active -= 1;
            return Some(k);
        }
        let to = self.place_for(k);
        self.update_alpha(to, k, highest);
        self.move_row(k, to);
        self.r[to][to] = self.s[to];
        if self.r[to][to] > 0.0 {
            return Some(to + 1);
        }
        self.found_zero(to)
    }

    /// Whether the Gram-Schmidt vector of the row at place k would surely be longer than the bound,
    /// with a margin for rounding (as FLINT does it).
    fn is_long(&self, k: usize, bound: &Integer) -> bool {
        let length = self.s[k - 1] - 2.0 * self.mu[k][k - 1] * self.r[k][k - 1];
        length > scaled(bound, -2 * self.exponents[k])
    }

    /// The place where the row at place `from` goes.
    fn place_for(&self, from: usize) -> usize {
        let mut k = from - 1;
        while k > self.zeros && !self.lovasz_holds(k, from) {
            k -= 1;
        }
        k
    }

    fn update_alpha(&mut self, to: usize, from: usize, highest: usize) {
        for alpha in &mut self.alpha[to..from] {
            *alpha = (*alpha).min(to);
        }
        self.alpha[to..=from].rotate_right(1);
        for alpha in &mut self.alpha[from + 1..=highest] {
            *alpha = (*alpha).min(to);
        }
        self.alpha[to] = to;
    }

    /// Moves the row at place `from` to the place `to` before it, with all that belongs to it.
    fn move_row(&mut self, from: usize, to: usize) {
        self.basis.rotate(to, from);
        self.approximations[to..=from].rotate_right(1);
        self.exponents[to..=from].rotate_right(1);
        self.extents[to..=from].rotate_right(1);
        self.norms[to..=from].rotate_right(1);
        self.ids[to..=from].rotate_right(1);
        self.mu[to..=from].rotate_right(1);
        self.r[to..=from].rotate_right(1);
    }

    /// The row at place `to` has no length left. If it is the first row that is not zero and really
    /// zero, it joins the zero rows; anything else means that doubles failed.
    fn found_zero(&mut self, to: usize) -> Option<usize> {
        if to != self.zeros || !self.basis.rows[to].iter().all(Integer::is_zero) {
            return None;
        }
        self.zeros += 1;
        if self.zeros < self.active {
            self.r[self.zeros][self.zeros] = self.norms[self.zeros];
        }
        Some(self.zeros + 1)
    }

    /// How many rows are kept. A row at the end is left out when half of its squared Gram-Schmidt
    /// length is above the bound, to allow for rounding (as FLINT does it).
    fn kept(&self, bound: Option<&Integer>) -> usize {
        let Some(bound) = bound else { return self.basis.rows.len() };
        let mut kept = self.active;
        while kept > self.zeros
            && self.r[kept - 1][kept - 1] > scaled(bound, 1 - 2 * self.exponents[kept - 1])
        {
            kept -= 1;
        }
        kept
    }
}

/// The highest place that was reached, and when all later rows are size-reduced too. That is done
/// now and then when a new row is reached, which keeps the entries of a knapsack small.
struct Progress {
    highest: usize,
    new_rows: usize,
    next_ahead: usize,
}

impl Progress {
    /// Notes that place k is reached, and says whether the later rows are to be size-reduced now.
    fn reaches(&mut self, k: usize) -> bool {
        if k <= self.highest {
            return false;
        }
        (self.highest, self.new_rows) = (k, self.new_rows + 1);
        if self.new_rows <= self.next_ahead {
            return false;
        }
        (self.next_ahead, self.new_rows) = (2 * self.next_ahead, 0);
        true
    }
}

/// How many columns come before the last zeros of the row.
fn extent(row: &[Integer]) -> usize {
    row.iter().rposition(|x| !x.is_zero()).map_or(0, |last| last + 1)
}

fn self_product(row: &[f64], width: usize) -> f64 {
    dot(&row[..width], &row[..width])
}
