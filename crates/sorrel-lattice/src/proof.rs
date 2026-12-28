//! A proof in doubles that a basis is reduced, or that it is not.
//!
//! The idea is that of Villard, "Certification of the QR factor R, and of lattice basis
//! reducedness", 2007: an approximate factor R of the Gram matrix G and an approximate inverse V of it
//! are computed in doubles, and the distances of R V and V^T G V from the unit matrix say how far R
//! can be from the true factor. Then each condition is decided with that margin.
//!
//! Rust has no rounding towards an infinity without unsafe code. So every bound here holds for
//! rounding to the nearest double, and a computed bound is moved one double outwards after each
//! operation, which makes it a bound of the exact result of that operation.
//!
//! The derivation, with u = 2^-53 and gamma(k) = k u / (1 - k u):
//!
//! 1. Row i is scaled by 2^-e_i, where e_i is the number of bits of its largest entry, and rounded to
//!    doubles a_i. Let |A| be the matrix of their absolute values. The products G' of the doubles
//!    differ from the exact Gram matrix G of the scaled rows by at most c (|A| |A|^T)_ij in each entry,
//!    with c = gamma(m) + 3u for m columns, because a sum of m products in doubles has a relative
//!    error of at most gamma(m) (Higham, "Accuracy and stability of numerical algorithms", 2002).
//!    When the entries are short, G is computed with exact integers and rounded once, and c = 2u.
//!    Tiny absolute errors from numbers below the smallest normal double are covered by 2^-900.
//! 2. With the computed R and V = R^-1, let X = R V - I and E = V^T G V - I. Bounds xi >= |X| and
//!    eps >= |E| in the Frobenius norm follow from the computed products and the error of computing
//!    them: gamma(d) |R| |V| for X, and kappa P P^T with P = |V|^T |A| and
//!    kappa = c + gamma(d) (1 + c + 4u) (2 + gamma(d)) for E.
//! 3. If eps < 1/2, the true factor R* of G gives I + E = (R* V)^T (R* V), and R* V = I + F with an
//!    upper triangular F. Then F is the upper part of E - F^T F with half of its diagonal, which has
//!    at most 1/sqrt(2) of its norm. So |F| <= (eps + |F|^2) / sqrt(2), and since F moves
//!    continuously from 0 along t E for t from 0 to 1, |F| <= phi = eps / (sqrt(2) (1 - eps)).
//! 4. R* = (I + F) V^-1 = (I + Y) R with Y = (F - X) (I + X)^-1, so |Y| <= psi = (phi + xi) / (1 - xi),
//!    and each entry of column i of R* is within psi times the length of column i of R.
//!
//! That G is positive definite, so that the rows are independent, follows from eps < 1.

use crate::float::{approximate, dot, most_bits, scaled, times_power_of_two};
use crate::lll::Claim;
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;

/// The rounding unit of doubles.
const U: f64 = f64::EPSILON / 2.0;

/// 2^-900, which covers every error from numbers below the smallest normal double, for up to 2^12
/// rows and 2^20 columns.
const TINY: f64 = f64::from_bits(123 << 52);

/// An upper and a lower bound of the exact result of the last operation.
fn up(x: f64) -> f64 {
    x.next_up()
}

fn down(x: f64) -> f64 {
    x.next_down()
}

/// A bound of the relative error of a sum of k products.
fn gamma(k: usize) -> f64 {
    let ku = k as f64 * U;
    up(ku / down(1.0 - ku))
}

/// Decides whether the rows satisfy the claim, if doubles are precise enough to do so. The rows must
/// not start with a zero row.
pub(crate) fn decide(
    rows: &[Vec<Integer>],
    claim: &Claim,
    limits: &Limits,
) -> Result<Option<bool>> {
    let d = rows.len();
    let columns = rows.first().map_or(0, Vec::len);
    if d > 1 << 12 || columns > 1 << 20 {
        return Ok(None);
    }
    let _room = limits.room(6 * d * d * size_of::<f64>())?;
    let mut scaled_rows = vec![Vec::new(); d];
    let exponents: Vec<i64> =
        rows.iter().zip(&mut scaled_rows).map(|(row, out)| approximate(row, out)).collect();
    limits.check()?;
    let gram = Square::gram(&scaled_rows);
    let c = up(gamma(columns) + 3.0 * U);
    let truth = Factor::new(&gram, &scaled_rows, c, &exponents).and_then(|f| f.decide(claim));
    limits.check()?;
    // Products of entries of up to 63 bits are cheap with exact integers, and then only their
    // rounding is an error. That gives a smaller margin.
    if truth.is_some() || rows.iter().any(|row| most_bits(row) > 63) {
        return Ok(truth);
    }
    let gram = Square::exact_gram(rows, &exponents);
    let factor = Factor::new(&gram, &scaled_rows, up(2.0 * U), &exponents);
    Ok(factor.and_then(|f| f.decide(claim)))
}

/// A square matrix of doubles, row by row.
struct Square {
    size: usize,
    entries: Vec<f64>,
}

impl Square {
    fn zero(size: usize) -> Square {
        Square { size, entries: vec![0.0; size * size] }
    }

    fn at(&self, i: usize, j: usize) -> f64 {
        self.entries[i * self.size + j]
    }

    fn set(&mut self, i: usize, j: usize, x: f64) {
        self.entries[i * self.size + j] = x;
    }

    /// The products of all pairs of rows, added up from the left.
    fn gram(rows: &[Vec<f64>]) -> Square {
        let mut gram = Square::zero(rows.len());
        for (i, a) in rows.iter().enumerate() {
            for (j, b) in rows[..=i].iter().enumerate() {
                let x = dot(a, b);
                gram.set(i, j, x);
                gram.set(j, i, x);
            }
        }
        gram
    }

    /// The exact products of all pairs of rows, each rounded to the nearest double in the scale of the
    /// rows.
    fn exact_gram(rows: &[Vec<Integer>], exponents: &[i64]) -> Square {
        let mut gram = Square::zero(rows.len());
        for (i, a) in rows.iter().enumerate() {
            for (j, b) in rows[..=i].iter().enumerate() {
                let x = scaled(&Integer::dot(a, b), -(exponents[i] + exponents[j]));
                gram.set(i, j, x);
                gram.set(j, i, x);
            }
        }
        gram
    }

    /// An upper bound of the Frobenius norm.
    fn norm(&self) -> f64 {
        up(self.entries.iter().fold(0.0, |sum, x| up(sum + up(x * x))).sqrt())
    }

    /// The sum of self[k][i] * self[k][j] over k < end.
    fn column_dot(&self, end: usize, i: usize, j: usize) -> f64 {
        (0..end).fold(0.0, |sum, k| sum + self.at(k, i) * self.at(k, j))
    }

    /// The upper triangular R with R^T R = self, if all pivots are positive.
    fn cholesky(&self) -> Option<Square> {
        let mut r = Square::zero(self.size);
        for j in 0..self.size {
            let pivot = self.at(j, j) - r.column_dot(j, j, j);
            if pivot.is_nan() || pivot <= 0.0 {
                return None;
            }
            r.set(j, j, pivot.sqrt());
            for i in j + 1..self.size {
                r.set(j, i, (self.at(j, i) - r.column_dot(j, j, i)) / r.at(j, j));
            }
        }
        Some(r)
    }

    /// The inverse of an upper triangular matrix, by back substitution for each column.
    fn inverse(&self) -> Square {
        let mut v = Square::zero(self.size);
        for i in 0..self.size {
            v.set(i, i, 1.0 / self.at(i, i));
            for j in (0..i).rev() {
                let sum = (j + 1..=i).fold(0.0, |sum, k| sum + self.at(j, k) * v.at(k, i));
                v.set(j, i, -sum / self.at(j, j));
            }
        }
        v
    }
}

/// The squared distance from the unit matrix of one computed entry of a product, as an upper bound.
/// A diagonal entry far from 1 gives infinity, because then subtracting 1 could round.
fn squared_distance(x: f64, is_diagonal: bool) -> f64 {
    match is_diagonal {
        true if (0.5..=2.0).contains(&x) => up((x - 1.0) * (x - 1.0)),
        true => f64::INFINITY,
        false => up(x * x),
    }
}

/// An upper bound of |R V - I|.
fn product_distance(r: &Square, v: &Square) -> f64 {
    let d = r.size;
    let mut sum = 0.0;
    for j in 0..d {
        for i in j..d {
            let x = (j..=i).fold(0.0, |sum, k| sum + r.at(j, k) * v.at(k, i));
            sum = up(sum + squared_distance(x, i == j));
        }
    }
    let rounding = up(up(gamma(d) * r.norm()) * v.norm());
    up(up(up(sum.sqrt()) + rounding) + TINY)
}

/// An upper bound of |V^T G V - I|, where G is known within c (|A| |A|^T)_ij for each entry.
fn gram_distance(gram: &Square, v: &Square, rows: &[Vec<f64>], c: f64) -> f64 {
    let g = gamma(gram.size);
    let kappa = up(c + up(up(g * up(1.0 + up(c + 4.0 * U))) * up(2.0 + g)));
    let largest = v.entries.iter().fold(0.0, |most: f64, x| most.max(x.abs()));
    let underflow = up(TINY * up(up(largest * largest) + up(largest + 1.0)));
    up(up(computed_gram_distance(gram, v) + up(kappa * spread(v, rows))) + underflow)
}

/// An upper bound of |P|^2 for P = |V|^T |A|, where A has the scaled rows in doubles.
fn spread(v: &Square, rows: &[Vec<f64>]) -> f64 {
    let columns = rows.first().map_or(0, Vec::len);
    let absolute: Vec<Vec<f64>> =
        rows.iter().map(|row| row.iter().map(|x| x.abs()).collect()).collect();
    // A sum of k products of numbers at least 0 is at most the computed one / (1 - gamma(k)).
    let factor = up(1.0 / down(1.0 - gamma(v.size)));
    let mut sum = 0.0;
    let mut p = vec![0.0; columns];
    for i in 0..v.size {
        p.fill(0.0);
        for (k, row) in absolute[..=i].iter().enumerate() {
            let x = v.at(k, i).abs();
            p.iter_mut().zip(row).for_each(|(p, y)| *p += x * y);
        }
        let square = |p: f64| up(up(up(p * factor) + TINY) * up(up(p * factor) + TINY));
        sum = p.iter().fold(sum, |sum, &p| up(sum + square(p)));
    }
    sum
}

/// An upper bound of the norm of the computed V^T (G V) - I, of which only the upper half is computed.
fn computed_gram_distance(gram: &Square, v: &Square) -> f64 {
    let d = gram.size;
    let mut w = Square::zero(d);
    for k in 0..d {
        for i in 0..d {
            w.set(k, i, (0..=i).fold(0.0, |sum, l| sum + gram.at(k, l) * v.at(l, i)));
        }
    }
    let mut sum = 0.0;
    for j in 0..d {
        for i in j..d {
            let x = (0..=j).fold(0.0, |sum, k| sum + v.at(k, j) * w.at(k, i));
            let square = squared_distance(x, i == j);
            sum = up(sum + if i == j { square } else { up(2.0 * square) });
        }
    }
    up(sum.sqrt())
}

/// The bound psi with R* = (I + Y) R and |Y| <= psi, if it can be shown.
fn relative_distance(gram: &Square, r: &Square, rows: &[Vec<f64>], c: f64) -> Option<f64> {
    let v = r.inverse();
    let xi = product_distance(r, &v);
    let eps = gram_distance(gram, &v, rows, c);
    if !(xi < 0.25 && eps < 0.25) {
        return None;
    }
    let phi = up(eps / down(down(std::f64::consts::SQRT_2) * down(1.0 - eps)));
    Some(up(up(phi + xi) / down(1.0 - xi)))
}

/// The true factor R* of the exact Gram matrix of the scaled rows, known up to a margin: each entry in
/// column i is within `margins[i]` of the computed one.
struct Factor {
    r: Square,
    margins: Vec<f64>,
    exponents: Vec<i64>,
}

impl Factor {
    fn new(gram: &Square, rows: &[Vec<f64>], c: f64, exponents: &[i64]) -> Option<Factor> {
        let r = gram.cholesky()?;
        let psi = relative_distance(gram, &r, rows, c)?;
        let square = |i: usize| (0..=i).fold(0.0, |sum, j| up(sum + up(r.at(j, i) * r.at(j, i))));
        let margins = (0..r.size).map(|i| up(psi * up(square(i).sqrt()))).collect();
        Some(Factor { r, margins, exponents: exponents.to_vec() })
    }

    /// The entry (j, i) of the true factor.
    fn entry(&self, j: usize, i: usize) -> Interval {
        let (x, margin) = (self.r.at(j, i), self.margins[i]);
        Interval { low: down(x - margin), high: up(x + margin) }
    }

    /// Whether all conditions are proven, or one is proven wrong, or neither.
    fn decide(&self, claim: &Claim) -> Option<bool> {
        let d = self.r.size;
        let mut all_proven = true;
        let mut note = |truth: Option<bool>| {
            all_proven &= truth == Some(true);
            truth == Some(false)
        };
        for i in 0..d.min(claim.kept) {
            if (0..i).any(|j| note(self.size_condition(j, i, claim))) {
                return Some(false);
            }
            if i > 0 && note(self.lovasz_condition(i, claim)) {
                return Some(false);
            }
        }
        if (claim.kept..d).any(|i| note(self.length_condition(i, claim))) {
            return Some(false);
        }
        all_proven.then_some(true)
    }

    /// |mu_ij| <= eta, which is |R*_ji| 2^(e_i - e_j) <= eta R*_jj.
    fn size_condition(&self, j: usize, i: usize, claim: &Claim) -> Option<bool> {
        let shift = self.exponents[i] - self.exponents[j];
        let pivot = self.entry(j, j).positive();
        compare(self.entry(j, i).magnitude(), shift, claim.eta.times(pivot))
    }

    /// delta |b*_j|^2 <= |b*_i|^2 + mu_ij^2 |b*_j|^2 for j = i - 1, which is
    /// delta R*_jj^2 4^(e_j - e_i) <= R*_ii^2 + R*_ji^2.
    fn lovasz_condition(&self, i: usize, claim: &Claim) -> Option<bool> {
        let j = i - 1;
        let shift = 2 * (self.exponents[j] - self.exponents[i]);
        let pivot = self.entry(j, j).positive();
        let own = self.entry(i, i).positive();
        let off = self.entry(j, i).magnitude();
        compare(claim.delta.times(pivot.times(pivot)), shift, own.times(own).plus(off.times(off)))
    }

    /// |b*_i|^2 > bound for a row that is left out, which is R*_ii^2 4^e_i > bound.
    fn length_condition(&self, i: usize, claim: &Claim) -> Option<bool> {
        let Some((bound, exponent)) = parts(claim.bound) else { return Some(true) };
        let own = self.entry(i, i).positive();
        let shift = 2 * self.exponents[i] - exponent;
        compare(own.times(own), shift, bound).map(|is_short| !is_short)
    }
}

/// A real number between two doubles. Here all of them are at least 0.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Interval {
    pub(crate) low: f64,
    pub(crate) high: f64,
}

impl Interval {
    /// The doubles next to the nearest double, which are on both sides of the number.
    pub(crate) fn around(x: f64) -> Interval {
        Interval { low: down(x), high: up(x) }
    }

    /// The same for a number that is known to be positive.
    fn positive(self) -> Interval {
        Interval { low: self.low.max(0.0), high: self.high }
    }

    /// The absolute value.
    fn magnitude(self) -> Interval {
        let low = if self.low > 0.0 {
            self.low
        } else if self.high < 0.0 {
            -self.high
        } else {
            0.0
        };
        Interval { low, high: self.low.abs().max(self.high.abs()) }
    }

    fn plus(self, other: Interval) -> Interval {
        Interval { low: down(self.low + other.low), high: up(self.high + other.high) }
    }

    /// The product, for numbers at least 0.
    fn times(self, other: Interval) -> Interval {
        Interval { low: down(self.low * other.low), high: up(self.high * other.high) }
    }
}

/// Whether a 2^k <= b is sure, or a 2^k > b is sure, or neither. Multiplying by 2^k for k >= 0 is exact
/// unless it gives infinity, so the power goes to the side where k >= 0.
fn compare(a: Interval, k: i64, b: Interval) -> Option<bool> {
    let (at_most, above) = if k >= 0 {
        (times_power_of_two(a.high, k) <= b.low, times_power_of_two(a.low, k) > b.high)
    } else {
        (a.high <= times_power_of_two(b.low, -k), a.low > times_power_of_two(b.high, -k))
    };
    if at_most {
        Some(true)
    } else if above {
        Some(false)
    } else {
        None
    }
}

/// The bound as m 2^e, with m between two doubles, or nothing if the bound is not positive. Then
/// every row of independent rows is longer.
fn parts(bound: &Integer) -> Option<(Interval, i64)> {
    if bound.is_negative() || bound.is_zero() {
        return None;
    }
    let size = scaled(bound, 0);
    if size.is_finite() {
        return Some((Interval::around(size), 0));
    }
    let (size, exponent) = bound.to_f64_parts();
    Some((Interval::around(size), exponent as i64))
}
