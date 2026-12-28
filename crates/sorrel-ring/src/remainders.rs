//! Integers from their remainders modulo many primes.

use crate::{PrimeField, Ring};
use sorrel_int::Integer;

/// The prime fields from the largest prime below 2^62 downwards. They never end in practice.
///
/// ```
/// use sorrel_int::Integer;
/// use sorrel_ring::{Ring, word_primes};
/// let field = word_primes().next().unwrap();
/// assert_eq!(field.characteristic(), Integer::from((1u64 << 62) - 57));
/// ```
pub fn word_primes() -> impl Iterator<Item = PrimeField> {
    let known = BELOW.iter().map(|&distance| PrimeField::proven((1 << 62) - u64::from(distance)));
    let next = (1 << 62) - u64::from(BELOW[BELOW.len() - 1]) - 2;
    let others = (1..=next).rev().step_by(2).filter_map(|p| PrimeField::new(p).ok());
    known.flatten().chain(others)
}

/// How far below 2^62 the first primes are. Looking for one takes longer than a small question that
/// needs it. A test looks for all of them.
#[rustfmt::skip]
const BELOW: [u16; 64] = [
    57, 87, 117, 143, 153, 167, 171, 195, 203, 273, 287, 317, 443, 483, 495, 575,
    581, 603, 633, 663, 765, 773, 777, 791, 813, 831, 923, 981, 993, 1001, 1007, 1017,
    1197, 1241, 1293, 1353, 1433, 1515, 1553, 1575, 1581, 1595, 1617, 1673, 1697, 1701, 1703, 1823,
    1881, 1911, 1923, 2043, 2073, 2103, 2141, 2187, 2217, 2247, 2285, 2351, 2367, 2375, 2397, 2421,
];

/// A list of integers of which more and more remainders become known.
///
/// With the product M of all primes so far, each number is known when it lies between -M/2 and M/2.
///
/// ```
/// use sorrel_int::Integer;
/// use sorrel_ring::{Remainders, Ring, word_primes};
/// let number = -Integer::from(10).power(30);
/// let mut known = Remainders::new(1);
/// for field in word_primes().take(2) {
///     known.add(&field, &[field.integer(&number)]);
/// }
/// assert_eq!(known.numbers(), [number]);
/// ```
#[derive(Clone, Debug)]
pub struct Remainders {
    modulus: Integer,
    /// From 0 up to the modulus.
    numbers: Vec<Integer>,
}

impl Remainders {
    /// Nothing is known yet about so many numbers.
    #[must_use]
    pub fn new(count: usize) -> Remainders {
        Remainders { modulus: Integer::ONE, numbers: vec![Integer::ZERO; count] }
    }

    /// How many numbers these are.
    #[must_use]
    pub fn count(&self) -> usize {
        self.numbers.len()
    }

    /// The product of all primes so far.
    #[must_use]
    pub fn modulus(&self) -> &Integer {
        &self.modulus
    }

    /// Adds the remainders modulo another prime. Says whether that changed any of the numbers.
    pub fn add(&mut self, field: &PrimeField, remainders: &[u64]) -> bool {
        // A prime can't divide the product of others, so there is always an inverse.
        let inverse = field.inverse(&field.integer(&self.modulus)).unwrap_or(0);
        let n = field.modulus();
        let (old, half) = (field.integer(&self.modulus), &self.modulus >> 1);
        let mut has_changed = false;
        for (number, &remainder) in self.numbers.iter_mut().zip(remainders) {
            let known = field.integer(number);
            let steps = n.mul(n.sub(remainder, known), inverse);
            // A negative number shows as one near the modulus, which every new prime moves up.
            let is_same = if *number > half { n.add(steps, 1) == 0 } else { steps == 0 };
            has_changed |= !is_same || old == 0;
            number.add_product(&self.modulus, &Integer::from(steps));
        }
        self.modulus *= field.characteristic();
        has_changed
    }

    /// The numbers, each the smallest in size with these remainders.
    #[must_use]
    pub fn numbers(&self) -> Vec<Integer> {
        let half = &self.modulus >> 1;
        let signed = |x: &Integer| if *x > half { x - &self.modulus } else { x.clone() };
        self.numbers.iter().map(signed).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_numbers_of_both_signs() {
        let long = Integer::from(10).power(90);
        for x in [long.clone(), -&long, &long - 1, Integer::ONE, -Integer::ONE, Integer::ZERO] {
            let mut known = Remainders::new(2);
            for field in word_primes().take(6) {
                known.add(&field, &[field.integer(&x), field.integer(&-&x)]);
            }
            assert_eq!(known.numbers(), [x.clone(), -x]);
        }
    }

    #[test]
    fn the_table_of_primes_has_all_of_them() {
        let searched = (1u64..1 << 62).rev().step_by(2).filter_map(|p| PrimeField::new(p).ok());
        let count = BELOW.len() + 3;
        assert!(searched.take(count).eq(word_primes().take(count)));
    }
}
