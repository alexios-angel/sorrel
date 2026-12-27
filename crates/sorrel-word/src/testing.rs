//! What the tests of this crate share.

use sorrel_base::Random;

/// Small, large, even, odd, prime and composite ones, and the borders between the methods.
pub const MODULI: [u64; 20] = [
    1,
    2,
    3,
    4,
    10,
    65_537,
    1_000_003,
    1_073_730_197,
    1_073_741_789,
    (1 << 30) + 3,
    (1 << 31) - 1,
    (1 << 32) - 5,
    1 << 32,
    (1 << 32) + 15,
    (1 << 50) - 27,
    (1 << 62) - 57,
    (1 << 63) - 25,
    1 << 63,
    (1 << 63) + 29,
    u64::MAX,
];

/// Residues, or only the largest one when `is_extreme`.
pub fn residues(random: &mut Random, count: usize, n: u64, is_extreme: bool) -> Vec<u64> {
    (0..count).map(|_| if is_extreme { n - 1 } else { random.word() % n }).collect()
}
