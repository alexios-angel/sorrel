//! What the tests of this crate share.

use crate::Integer;
use sorrel_base::Random;

/// Numbers of all sizes and both signs, with those among them that are most often done wrong.
pub fn integers(seed: u64, count: usize) -> Vec<Integer> {
    let mut random = Random::new(seed);
    let special = [0, 1, -1, 2, i64::MAX, i64::MIN, i64::MIN + 1];
    let mut list: Vec<Integer> = special.into_iter().map(Integer::from).collect();
    list.push(Integer::from(u64::MAX));
    list.push(Integer::from(1u64 << 63));
    while list.len() < count {
        let size = [1, 1, 1, 2, 3, 5, 20][random.below(7)];
        let mut digits = random.digits(size, list.len() % 3);
        digits[size - 1] >>= random.below(64);
        list.push(Integer::from_digits(random.below(2) == 0, &digits));
    }
    list
}
