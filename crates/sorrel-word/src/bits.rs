//! Products of matrices modulo 2, with 64 entries in each word.

use sorrel_base::{Limits, Result};

/// So many rows of the right matrix are handled together, each with a table of all their sums.
const TABLES: usize = 4;

/// Writes the entries as single bits, each row into words of its own.
fn pack(columns: usize, entries: &[u64]) -> Vec<u64> {
    let word = |bits: &[u64]| bits.iter().rev().fold(0, |word, bit| word << 1 | bit & 1);
    entries.chunks_exact(columns).flat_map(|row| row.chunks(64).map(word)).collect()
}

/// All sums of up to eight rows: entry `i` of the table, which starts with zeros, becomes the sum of
/// those rows whose bit is set in `i`.
///
/// Arlazarov, Dinic, Kronrod and Faradzhev, "On economical construction of the transitive closure of an
/// oriented graph", 1970.
fn sums(table: &mut [u64], rows: &[u64], width: usize) {
    for (bit, row) in rows.chunks_exact(width).enumerate() {
        let (known, new) = table.split_at_mut(width << bit);
        for (new, known) in new.chunks_exact_mut(width).zip(known.chunks_exact(width)) {
            new.iter_mut().zip(known).zip(row).for_each(|((new, a), b)| *new = a ^ b);
        }
    }
}

/// The product, see [`multiply_matrices`](crate::multiply_matrices).
pub(crate) fn multiply(
    [rows, middle, columns]: [usize; 3],
    a: &[u64],
    b: &[u64],
    limits: &Limits,
) -> Result<Vec<u64>> {
    let (left_width, width) = (middle.div_ceil(64), columns.div_ceil(64));
    let _room = limits.room(8 * (rows * left_width + (middle + rows + 256 * TABLES) * width))?;
    let left = pack(middle, a);
    let mut out = vec![0; rows * width];
    for (block, some_rows) in pack(columns, b).chunks(8 * width * TABLES).enumerate() {
        limits.check()?;
        let tables = tables(some_rows, width);
        // Every word of the left matrix has the bits for two blocks.
        let choices = left.iter().skip(block / 2).step_by(left_width);
        for (out, bits) in out.chunks_exact_mut(width).zip(choices) {
            add_sums(out, &tables, (bits >> (block % 2 * 32)) as u32);
        }
    }
    Ok(out.chunks_exact(width).flat_map(|row| unpack(columns, row)).collect())
}

/// The tables for some rows, one after the other.
fn tables(rows: &[u64], width: usize) -> Vec<u64> {
    let mut tables = vec![0; 256 * width * TABLES];
    for (table, eight) in tables.chunks_exact_mut(256 * width).zip(rows.chunks(8 * width)) {
        sums(table, eight, width);
    }
    tables
}

/// The first entries of a packed row.
fn unpack(count: usize, row: &[u64]) -> impl Iterator<Item = u64> {
    (0..count).map(|j| row[j / 64] >> (j % 64) & 1)
}

/// Adds one sum from each table. Each of the four bytes of `choice` says which one.
#[inline]
fn add_sums(out: &mut [u64], tables: &[u64], choice: u32) {
    let width = out.len();
    let part = |i: usize| {
        let entry = 256 * i + usize::from(choice.to_le_bytes()[i]);
        &tables[entry * width..][..width]
    };
    let [a, b, c, d] = [part(0), part(1), part(2), part(3)];
    for (i, out) in out.iter_mut().enumerate() {
        *out ^= a[i] ^ b[i] ^ c[i] ^ d[i];
    }
}
