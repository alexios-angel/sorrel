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
    (1u64..1 << 62).rev().step_by(2).filter_map(|p| PrimeField::new(p).ok())
}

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
