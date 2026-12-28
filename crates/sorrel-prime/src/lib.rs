//! Primes: which numbers are prime, the primes in a range, and the factors of integers.
//!
//! ```
//! use sorrel_base::Limits;
//! use sorrel_prime::Primes;
//! let first: Vec<u64> = Primes::new(0, 20, &Limits::none()).map(Result::unwrap).collect();
//! assert_eq!(first, [2, 3, 5, 7, 11, 13, 17, 19]);
//! ```
#![forbid(unsafe_code)]

mod count;
mod primality;
mod sieve;
mod strong;
mod word;

pub use count::{nth_prime, prime_count};
pub use primality::{
    Primality, next_prime_word, next_probable_prime, previous_prime_word, primality,
    probable_primality,
};
pub use sieve::Primes;
pub use word::factor_word;
