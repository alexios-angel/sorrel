//! What the tests of this crate share.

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

/// Random numbers that are the same in each run (Steele, Lea and Flood, "Fast Splittable Pseudorandom
/// Number Generators", 2014).
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random(seed)
    }
    pub fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, limit: usize) -> usize {
        (self.word() % limit as u64) as usize
    }
    /// Residues, or only the largest one when `is_extreme`.
    pub fn residues(&mut self, count: usize, n: u64, is_extreme: bool) -> Vec<u64> {
        (0..count).map(|_| if is_extreme { n - 1 } else { self.word() % n }).collect()
    }
    /// Digits of a large number: random ones, only the largest one, or mostly zeros.
    pub fn digits(&mut self, count: usize, kind: usize) -> Vec<u64> {
        let mut digit = || match kind {
            0 => self.word(),
            1 => u64::MAX,
            _ if self.below(4) == 0 => self.word(),
            _ => 0,
        };
        (0..count).map(|_| digit()).collect()
    }
}
