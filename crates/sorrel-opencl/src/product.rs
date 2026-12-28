//! A product of matrices on a GPU: into tiles, over to the GPU in small pieces, and back.
#![deny(unsafe_code)]

use crate::driver::{Gpu, Lists};
use sorrel_base::{Limits, Result};
use std::ops::Range;
use std::time::{Duration, Instant};

/// The rows and the columns of a tile, as `tools/kernels.py` has them.
pub(crate) const ROWS: usize = 4;
pub(crate) const COLUMNS: usize = 16;
/// The GPU works for about this long before the limits are looked at again. A screen that the same GPU
/// draws would stand still for as long.
const PIECE: Duration = Duration::from_millis(50);
/// So many products of entries in the first piece, before anything is known about the GPU. The one in a
/// notebook from 2024 needs 5 ms for them.
const FIRST: usize = 1 << 30;

/// The product modulo p, which is not checked yet. No side may be 0, and p must be from 3 to 2^30.
pub(crate) fn multiply(
    gpu: &Gpu,
    shape: [usize; 3],
    a: &[u64],
    b: &[u64],
    p: u64,
    limits: &Limits,
) -> Result<Vec<u64>> {
    let [rows, middle, columns] = shape;
    let (tiles, depth) = tiles(shape);
    // Once here, and once more on the GPU, which has the same memory in most computers.
    let _room = limits.room(bytes(tiles, depth).saturating_mul(2))?;
    let left = strips::<ROWS>([rows, depth, middle], |i, k| a[i * middle + k], limits)?;
    let entry = |j, k| b[k * columns + j];
    let right = strips::<COLUMNS>([columns, depth, middle], entry, limits)?;
    let lists = Lists::new(gpu, [&left, &right], [tiles[0], tiles[1], depth / 8], numbers(p))?;
    drop((left, right));
    in_pieces(tiles, ROWS * COLUMNS * depth, limits, |piece| lists.run(piece))?;
    row_by_row(&lists.read()?, rows, columns, limits)
}

/// What the kernel wants to know about p: the largest multiple up to 2^63, and 2^64 / p.
fn numbers(p: u64) -> [u64; 3] {
    [p, (1 << 63) / p * p, ((1u128 << 64) / u128::from(p)) as u64]
}

/// The tiles down and across, and the length of a strip, which has whole groups of eight.
fn tiles([rows, middle, columns]: [usize; 3]) -> ([usize; 2], usize) {
    ([rows.div_ceil(ROWS), columns.div_ceil(COLUMNS)], middle.next_multiple_of(8))
}

/// How much memory both matrices and their product take in this form.
fn bytes([down, across]: [usize; 2], depth: usize) -> usize {
    let lists = [[down, depth, ROWS], [across, depth, COLUMNS], [down, across, ROWS * COLUMNS]];
    let sizes = lists.map(|sides| sides.into_iter().fold(size_of::<u32>(), usize::saturating_mul));
    sizes.into_iter().fold(0, usize::saturating_add)
}

/// Puts the tiles together.
fn row_by_row(tiles: &[u32], rows: usize, columns: usize, limits: &Limits) -> Result<Vec<u64>> {
    let mut out = vec![0; rows * columns];
    let in_a_row = columns.div_ceil(COLUMNS) * ROWS * COLUMNS;
    for (i, row) in out.chunks_exact_mut(columns).enumerate() {
        limits.check()?;
        let tiles = tiles[i / ROWS * in_a_row..].as_chunks::<{ ROWS * COLUMNS }>().0;
        for (part, tile) in row.chunks_mut(COLUMNS).zip(tiles) {
            let entries = &tile[i % ROWS * COLUMNS..];
            part.iter_mut().zip(entries).for_each(|(out, &x)| *out = u64::from(x));
        }
    }
    Ok(out)
}

/// Copies lines side by side, N at a time, in the order in which the kernel reads them. `entry(line, k)`
/// is the entry of a line at the place k. A strip has `depth` places. The missing ones after `length`
/// and the missing lines are zeros.
fn strips<const N: usize>(
    [lines, depth, length]: [usize; 3],
    entry: impl Fn(usize, usize) -> u64,
    limits: &Limits,
) -> Result<Vec<u32>> {
    let mut out = vec![0; lines.div_ceil(N) * depth * N];
    for (strip, first) in out.chunks_exact_mut(depth * N).zip((0..lines).step_by(N)) {
        limits.check()?;
        for (k, places) in strip.as_chunks_mut::<N>().0.iter_mut().enumerate().take(length) {
            let lines = first..lines.min(first + N);
            places.iter_mut().zip(lines).for_each(|(out, line)| *out = entry(line, k) as u32);
        }
    }
    Ok(out)
}

/// Runs all tiles in pieces that take about as long as they should. `work` is the number of products of
/// entries in one tile.
fn in_pieces(
    [down, across]: [usize; 2],
    work: usize,
    limits: &Limits,
    run: impl Fn([Range<usize>; 2]) -> Result<()>,
) -> Result<()> {
    let (mut start, mut size) = (0, (FIRST / work).max(1));
    while start < down * across {
        limits.check()?;
        let piece = piece(start, size, [down, across]);
        let done = piece[0].len() * piece[1].len();
        let clock = Instant::now();
        run(piece)?;
        // A first call can be slow for other reasons, and a clock can stand still, so the size changes
        // slowly.
        let ratio = PIECE.as_secs_f64() / clock.elapsed().as_secs_f64().max(1e-6);
        size = ((done as f64 * ratio.clamp(0.25, 4.0)) as usize).max(1);
        start += done;
    }
    Ok(())
}

/// The next tiles, about `size` of them: some whole rows of tiles, or a part of one row.
fn piece(start: usize, size: usize, [down, across]: [usize; 2]) -> [Range<usize>; 2] {
    let (row, column) = (start / across, start % across);
    if column > 0 || size < across {
        return [row..row + 1, column..across.min(column.saturating_add(size))];
    }
    [row..down.min(row + size / across), 0..across]
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::{Error, Stop};
    use std::cell::RefCell;

    fn check_pieces([down, across]: [usize; 2], work: usize) {
        let seen = RefCell::new(Vec::new());
        let run = |[rows, columns]: [Range<usize>; 2]| {
            let row = |i: usize| columns.clone().map(move |j| i * across + j);
            seen.borrow_mut().extend(rows.flat_map(row));
            Ok(())
        };
        in_pieces([down, across], work, &Limits::none(), run).unwrap();
        assert!(seen.into_inner().into_iter().eq(0..down * across), "{down} {across} {work}");
    }

    #[test]
    fn pieces_cover_every_tile_once() {
        for sides in [[1, 1], [1, 9], [9, 1], [7, 5], [40, 30]] {
            for work in [1, FIRST / 11, FIRST / 3, FIRST, usize::MAX] {
                check_pieces(sides, work);
            }
        }
    }

    #[test]
    fn tiles_are_put_together() {
        // Three rows and 18 columns are two tiles, where the first one has 64 numbers.
        let tiles: Vec<u32> = (0..128).collect();
        let row = |i: u64| (16 * i..16 * i + 16).chain([64 + 16 * i, 65 + 16 * i]);
        let right: Vec<u64> = (0..3).flat_map(row).collect();
        assert_eq!(row_by_row(&tiles, 3, 18, &Limits::none()), Ok(right));
    }

    #[test]
    fn work_can_be_stopped_between_pieces() {
        let limits = Limits::none().with_seconds(0.05).unwrap();
        let start = Instant::now();
        let slow = |_| {
            std::thread::sleep(Duration::from_millis(20));
            Ok(())
        };
        let result = in_pieces([1000, 1000], FIRST, &limits, slow);
        assert_eq!(result, Err(Error::Stopped(Stop::Time)));
        assert!(start.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn lines_are_cut_into_strips() {
        let entry = |line, k| (10 * line + k) as u64;
        let right = vec![0, 10, 1, 11, 2, 12, 0, 0, 20, 0, 21, 0, 22, 0, 0, 0];
        assert_eq!(strips::<2>([3, 4, 3], entry, &Limits::none()), Ok(right));
    }
}
