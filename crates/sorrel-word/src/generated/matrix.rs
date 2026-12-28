//! Written by tools/kernels.py from kernels/matrix.mlir. Change that, not this file.

use core::array::from_fn;

pub(crate) fn matrix_tile<const ROWS: usize, const COLUMNS: usize>(
    left: &[[u32; ROWS]],
    right: &[[u32; COLUMNS]],
    out: &mut [[u32; COLUMNS]; ROWS],
    runs: usize,
    p: u64,
    fold: u64,
    reciprocal: u64,
) {
    let mut before: [[u64; COLUMNS]; ROWS] = [[0; COLUMNS]; ROWS];
    for run in 0..runs {
        let first: usize = run.wrapping_mul(8);
        let mut so_far: [[u64; COLUMNS]; ROWS] = before;
        for t in 0..8 {
            let k: usize = first.wrapping_add(t);
            let x: [u32; ROWS] = left[k];
            let y: [u32; COLUMNS] = right[k];
            let x_wide: [u64; ROWS] = from_fn(|i| x[i] as u64);
            let y_wide: [u64; COLUMNS] = from_fn(|j| y[j] as u64);
            let product: [[u64; COLUMNS]; ROWS] =
                from_fn(|i| from_fn(|j| x_wide[i].wrapping_mul(y_wide[j])));
            let next: [[u64; COLUMNS]; ROWS] =
                from_fn(|i| from_fn(|j| so_far[i][j].wrapping_add(product[i][j])));
            so_far = next;
        }
        let is_large: [[u64; COLUMNS]; ROWS] =
            from_fn(|i| from_fn(|j| ((so_far[i][j] as i64) >> 63) as u64));
        let extra: [[u64; COLUMNS]; ROWS] = from_fn(|i| from_fn(|j| is_large[i][j] & fold));
        let less: [[u64; COLUMNS]; ROWS] =
            from_fn(|i| from_fn(|j| so_far[i][j].wrapping_sub(extra[i][j])));
        before = less;
    }
    let quotient: [[u64; COLUMNS]; ROWS] = from_fn(|i| {
        from_fn(|j| ((u128::from(before[i][j]) * u128::from(reciprocal)) >> 64) as u64)
    });
    let part: [[u64; COLUMNS]; ROWS] = from_fn(|i| from_fn(|j| quotient[i][j].wrapping_mul(p)));
    let rest: [[u64; COLUMNS]; ROWS] =
        from_fn(|i| from_fn(|j| before[i][j].wrapping_sub(part[i][j])));
    let other: [[u64; COLUMNS]; ROWS] = from_fn(|i| from_fn(|j| rest[i][j].wrapping_sub(p)));
    let smaller: [[u64; COLUMNS]; ROWS] = from_fn(|i| from_fn(|j| rest[i][j].min(other[i][j])));
    let entry: [[u32; COLUMNS]; ROWS] = from_fn(|i| from_fn(|j| smaller[i][j] as u32));
    *out = entry;
}
