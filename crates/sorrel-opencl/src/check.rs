//! A check of a product of matrices that takes far less time than the product.
//!
//! For a random vector x, A (B x) is compared with C x (Freivalds, "Probabilistic machines can use less
//! running time", IFIP Congress 1977). If C is not A B, then both are the same for at most one of p
//! vectors. This shares no code with the kernels, so that it can't share a mistake with them.
#![deny(unsafe_code)]

use sorrel_base::{Limits, Result};
use sorrel_ring::{PrimeField, Ring};
use std::hash::{BuildHasher, RandomState};

/// A wrong product is taken for a right one with a chance of at most 2^-57, which is below 10^-17.
const BITS: f64 = 57.0;

/// How many random vectors are needed: 2 for the largest primes, and 36 modulo 3.
pub(crate) fn rounds(field: &PrimeField) -> usize {
    (BITS / (field.modulus().value() as f64).log2()).ceil() as usize
}

/// Whether `c` is the product of `a` and `b`, all given row by row.
pub(crate) fn is_product(
    field: &PrimeField,
    [rows, middle, columns]: [usize; 3],
    [a, b, c]: [&[u64]; 3],
    limits: &Limits,
) -> Result<bool> {
    if a.len() != rows * middle || b.len() != middle * columns || c.len() != rows * columns {
        return Ok(false);
    }
    let (p, rounds) = (field.modulus().value(), rounds(field));
    // Its keys come from the operating system. So nobody can find a wrong product in advance that would
    // pass.
    let random = RandomState::new();
    for round in 0..rounds {
        let x: Vec<u64> = (0..columns).map(|i| random.hash_one((round, i)) % p).collect();
        let y = times(field, b, &x, limits)?;
        if times(field, a, &y, limits)? != times(field, c, &x, limits)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The product of a matrix and a vector.
fn times(field: &PrimeField, matrix: &[u64], x: &[u64], limits: &Limits) -> Result<Vec<u64>> {
    let entry = |row: &[u64]| limits.check().map(|()| field.dot(row, x));
    matrix.chunks_exact(x.len().max(1)).map(entry).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Random;

    #[test]
    fn right_products_pass_and_wrong_ones_do_not() {
        let mut random = Random::new(1977);
        for p in [3, 257, 65_537, 1_073_741_789] {
            let field = PrimeField::new(p).unwrap();
            let shape = [7, 5, 6];
            let [a, b] = [35, 30].map(|n| (0..n).map(|_| random.word() % p).collect::<Vec<_>>());
            let mut c = field.mul_matrices(shape, &a, &b, &Limits::none()).unwrap();
            assert_eq!(is_product(&field, shape, [&a, &b, &c], &Limits::none()), Ok(true));
            for place in 0..c.len() {
                let right = c[place];
                // One entry that is wrong by one, or that is p too large, is enough.
                c[place] = field.add(&right, &1);
                assert_eq!(is_product(&field, shape, [&a, &b, &c], &Limits::none()), Ok(false));
                c[place] = right;
            }
            assert_eq!(is_product(&field, shape, [&a, &b, &c[1..]], &Limits::none()), Ok(false));
        }
    }

    #[test]
    fn one_round_is_not_enough_for_a_small_prime() {
        // Modulo 3, one vector in three doesn't notice. Out of 200 wrong products none may pass.
        let field = PrimeField::new(3).unwrap();
        for _ in 0..200 {
            let lists: [&[u64]; 3] = [&[1, 0, 0, 1], &[1, 0, 0, 1], &[1, 0, 1, 1]];
            assert_eq!(is_product(&field, [2, 2, 2], lists, &Limits::none()), Ok(false));
        }
    }
}
