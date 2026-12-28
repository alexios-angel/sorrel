//! Products of matrices modulo a number of one word.
//!
//! For a modulus below 2^30 the work is done in tiles of a few rows and columns, by a kernel from
//! `kernels/matrix.mlir`. Around it are the usual loops for the caches: a part of both matrices is
//! copied in the order in which the kernel reads it (Goto and van de Geijn, "Anatomy of high-performance
//! matrix multiplication", ACM Transactions on Mathematical Software 34, 2008).

use crate::generated::matrix::matrix_tile;
use crate::{Modulus, bits};
use sorrel_base::{Error, Limits, Result};
use std::ops::Range;
use std::sync::Mutex;

/// The columns of a tile. The wide one needs sixteen registers of 256 bits, or 32 smaller ones.
const COLUMNS: usize =
    if cfg!(any(target_feature = "avx2", target_arch = "aarch64")) { 8 } else { 4 };
const ROWS: usize = 4;
/// Rows of the right matrix in one block, so that a strip of it fits into the first cache.
const DEPTH: usize = 512;
/// Rows of the left matrix in one block, so that the block fits into the second cache.
const HEIGHT: usize = 64;
/// Below this many products of entries, copying costs more than the kernel saves.
const TINY: usize = 500;

/// The matrix product `a * b` modulo n. `a` has `shape[0]` rows and `shape[1]` columns, and `b` has
/// `shape[1]` rows and `shape[2]` columns. Both are given row by row, and their entries are below n.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_word::{Modulus, multiply_matrices};
/// let n = Modulus::new(10).unwrap();
/// let product = multiply_matrices([2, 2, 1], &[1, 2, 3, 4], &[5, 6], &n, &Limits::none());
/// assert_eq!(product, Ok(vec![7, 9]));
/// ```
pub fn multiply_matrices(
    shape: [usize; 3],
    a: &[u64],
    b: &[u64],
    n: &Modulus,
    limits: &Limits,
) -> Result<Vec<u64>> {
    let [rows, middle, columns] = shape;
    if rows.checked_mul(middle) != Some(a.len()) || middle.checked_mul(columns) != Some(b.len()) {
        return Err(Error::invalid(
            "the matrices have more or fewer entries than their shapes say",
        ));
    }
    let size = rows.checked_mul(columns).ok_or(Error::Stopped(sorrel_base::Stop::Memory))?;
    let _room = limits.room(size.saturating_mul(8))?;
    if middle == 0 || size == 0 {
        return Ok(vec![0; size]);
    }
    match n.value() {
        2 if middle >= 64 => bits::multiply(shape, a, b, limits),
        ..1_073_741_824 if size.saturating_mul(middle) >= TINY => {
            Tiles::new(shape, a, b, n.value()).product::<COLUMNS>(limits)
        }
        _ => by_dot_products(shape, a, b, n, limits),
    }
}

/// One dot product for each entry.
fn by_dot_products(
    [_, middle, columns]: [usize; 3],
    a: &[u64],
    b: &[u64],
    n: &Modulus,
    limits: &Limits,
) -> Result<Vec<u64>> {
    let column = |j: usize| b.iter().skip(j).step_by(columns).copied();
    let turned: Vec<u64> = (0..columns).flat_map(column).collect();
    let mut out = Vec::with_capacity(a.len() / middle * columns);
    for row in a.chunks_exact(middle) {
        limits.check()?;
        out.extend(turned.chunks_exact(middle).map(|column| n.dot(row, column)));
    }
    Ok(out)
}

/// Some lines of a matrix, side by side: the kernel reads one array after the other.
type Strip<const N: usize> = Vec<[u32; N]>;

/// Copies some lines into a strip. `entry(line, k)` is the entry of a line at the place `k`. Missing
/// lines and places are zeros, because the kernel wants groups of eight.
fn strip<const N: usize>(
    lines: Range<usize>,
    depth: usize,
    entry: &impl Fn(usize, usize) -> u64,
) -> Strip<N> {
    let mut strip = vec![[0; N]; depth.next_multiple_of(8)];
    for (k, out) in strip.iter_mut().enumerate().take(depth) {
        lines.clone().zip(out).for_each(|(line, out)| *out = entry(line, k) as u32);
    }
    strip
}

/// Cuts lines into strips.
fn strips<const N: usize>(
    lines: usize,
    depth: usize,
    entry: impl Fn(usize, usize) -> u64,
) -> Vec<Strip<N>> {
    (0..lines).step_by(N).map(|first| strip(first..lines, depth, &entry)).collect()
}

/// One product by the kernel.
struct Tiles<'a> {
    shape: [usize; 3],
    a: &'a [u64],
    b: &'a [u64],
    p: u64,
    /// The largest multiple of p up to 2^63.
    fold: u64,
    /// 2^64 / p, rounded down.
    reciprocal: u64,
}

impl<'a> Tiles<'a> {
    fn new(shape: [usize; 3], a: &'a [u64], b: &'a [u64], p: u64) -> Self {
        let reciprocal = ((1u128 << 64) / u128::from(p)).min(u128::from(u64::MAX)) as u64;
        Tiles { shape, a, b, p, fold: (1 << 63) / p * p, reciprocal }
    }

    /// The product, in tiles with N columns.
    fn product<const N: usize>(&self, limits: &Limits) -> Result<Vec<u64>> {
        let [rows, middle, columns] = self.shape;
        let mut out = vec![0; rows * columns];
        for first in (0..middle).step_by(DEPTH) {
            self.add_block::<N>(&mut out, first..middle.min(first + DEPTH), limits)?;
        }
        Ok(out)
    }

    /// Adds to the result what a few columns of the left matrix contribute.
    fn add_block<const N: usize>(
        &self,
        out: &mut [u64],
        depth: Range<usize>,
        limits: &Limits,
    ) -> Result<()> {
        let [rows, _, columns] = self.shape;
        let entry = |j: usize, k: usize| self.b[(depth.start + k) * columns + j];
        let right = strips::<N>(columns, depth.len(), entry);
        let parts = Mutex::new(out.chunks_mut(HEIGHT * columns).enumerate());
        let next = || parts.lock().map_or(None, |mut parts| parts.next());
        // Every thread takes the next part of the result until there is none left.
        let work = || {
            while let Some((i, part)) = next() {
                limits.check()?;
                self.add_part(part, i * HEIGHT, depth.clone(), &right);
            }
            Ok(())
        };
        on_threads(limits.threads().min(rows.div_ceil(HEIGHT)), &work)
    }

    /// The same for some rows of the result, from `row` on.
    fn add_part<const N: usize>(
        &self,
        part: &mut [u64],
        row: usize,
        depth: Range<usize>,
        right: &[Strip<N>],
    ) {
        let [_, middle, columns] = self.shape;
        let entry = |i: usize, k: usize| self.a[(row + i) * middle + depth.start + k];
        let left = strips::<ROWS>(part.len() / columns, depth.len(), entry);
        for (j, right) in right.iter().enumerate() {
            for (rows, left) in part.chunks_mut(ROWS * columns).zip(&left) {
                self.add_tile(rows, j * N, left, right);
            }
        }
    }

    /// Adds one tile to the result, from a column on.
    fn add_tile<const N: usize>(
        &self,
        rows: &mut [u64],
        column: usize,
        left: &[[u32; ROWS]],
        right: &[[u32; N]],
    ) {
        let mut tile = [[0; N]; ROWS];
        matrix_tile(left, right, &mut tile, left.len() / 8, self.p, self.fold, self.reciprocal);
        for (row, tile) in rows.chunks_exact_mut(self.shape[2]).zip(&tile) {
            let out = row[column..].iter_mut().zip(tile);
            out.for_each(|(out, &x)| *out = add(*out, x, self.p));
        }
    }
}

/// Runs the same work on several threads, this one included.
fn on_threads(count: usize, work: &(impl Fn() -> Result<()> + Sync)) -> Result<()> {
    std::thread::scope(|scope| {
        let others: Vec<_> = (1..count).map(|_| scope.spawn(work)).collect();
        let own = work();
        let stopped = Err(Error::unsupported("a thread that stopped without a reason"));
        let results = others.into_iter().map(|other| other.join().unwrap_or(stopped.clone()));
        results.fold(own, Result::and)
    })
}

#[inline]
fn add(a: u64, b: u32, p: u64) -> u64 {
    let sum = a + u64::from(b);
    sum.min(sum.wrapping_sub(p))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{MODULI, residues};
    use sorrel_base::Random;

    fn check([rows, middle, columns]: [usize; 3], n: u64, is_extreme: bool, limits: &Limits) {
        let mut random = Random::new(n ^ middle as u64);
        let a = residues(&mut random, rows * middle, n, is_extreme);
        let b = residues(&mut random, middle * columns, n, is_extreme);
        let n = Modulus::new(n).unwrap();
        let entry = |i: usize, j: usize| {
            (0..middle).fold(0, |sum, k| n.mul_add(a[i * middle + k], b[k * columns + j], sum))
        };
        let slow: Vec<u64> = (0..rows)
            .flat_map(|i| (0..columns).map(move |j| entry(i, j)).collect::<Vec<_>>())
            .collect();
        let shape = [rows, middle, columns];
        let fast = multiply_matrices(shape, &a, &b, &n, limits).unwrap();
        assert!(fast == slow, "{shape:?} modulo {}", n.value());
        if n.value() < 1 << 30 && middle > 0 {
            // Both sizes of a tile, whichever this processor uses.
            let tiles = Tiles::new(shape, &a, &b, n.value());
            assert!(tiles.product::<4>(limits).unwrap() == slow, "{shape:?} in tiles");
            assert!(tiles.product::<8>(limits).unwrap() == slow, "{shape:?} in tiles");
        }
    }

    #[test]
    fn all_shapes_and_moduli() {
        let shapes =
            [[1, 1, 1], [3, 5, 2], [4, 8, 8], [5, 9, 17], [0, 3, 2], [2, 0, 3], [70, 30, 9]];
        // Random primes matter: a kernel that forgets a step can be right for the largest one.
        let more = [3, 65_537, 1_000_003, 1_073_701_693, 1_073_741_789, (1 << 30) - 1];
        for n in MODULI.into_iter().chain(more) {
            for shape in shapes {
                check(shape, n, false, &Limits::none());
                check(shape, n, true, &Limits::none());
            }
        }
    }

    #[test]
    fn more_than_one_block() {
        let threads = Limits::none().with_threads(3);
        // Modulo 1,073,741,789 the kernel's first remainder is hardly ever p or more. Modulo the next prime
        // one in four is, and only the sum of two blocks shows whether the kernel mends that.
        for n in [2, 1_073_741_789, 1_073_701_693, 4_611_686_018_427_387_847] {
            check([130, 600, 13], n, false, &threads);
            check([9, 1030, 9], n, true, &Limits::none());
        }
    }

    #[test]
    fn limits_and_wrong_shapes() {
        let n = Modulus::new(7).unwrap();
        let list = vec![1; 100 * 100];
        let shape = [100, 100, 100];
        let limits = Limits::none().with_bytes(1000);
        assert!(multiply_matrices(shape, &list, &list, &n, &limits).is_err());
        let limits = Limits::none().with_seconds(0.0).unwrap();
        assert!(multiply_matrices(shape, &list, &list, &n, &limits).is_err());
        assert!(multiply_matrices([100, 99, 100], &list, &list, &n, &Limits::none()).is_err());
        assert!(multiply_matrices([usize::MAX, 0, 2], &[], &[], &n, &Limits::none()).is_err());
    }
}
