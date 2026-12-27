//! Numbers that look random, for tests and for algorithms that need a choice.

/// Numbers that look random and are the same in each run, so that every answer can be repeated.
///
/// The method is Steele, Lea and Flood, "Fast splittable pseudorandom number generators", 2014.
///
/// ```
/// use sorrel_base::Random;
/// let (mut a, mut b) = (Random::new(1), Random::new(1));
/// assert_eq!(a.word(), b.word());
/// assert!(a.below(10) < 10);
/// ```
#[derive(Clone, Debug)]
pub struct Random(u64);

impl Random {
    /// Starts at a number that says which of the many sequences to use.
    #[must_use]
    pub fn new(seed: u64) -> Random {
        Random(seed)
    }

    /// The next 64 bits.
    pub fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number below a limit. Zero counts as one here.
    pub fn below(&mut self, limit: usize) -> usize {
        (self.word() % limit.max(1) as u64) as usize
    }

    /// Digits of 64 bits that find mistakes with carries: random ones for kind 0, only the largest one
    /// for kind 1, and mostly zeros for all others.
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
