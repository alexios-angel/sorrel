//! Primes: which numbers are prime, the primes in a range, and the factors of integers.
//!
//! ```
//! use sorrel_base::Limits;
//! use sorrel_prime::Primes;
//! let first: Vec<u64> = Primes::new(0, 20, &Limits::none()).map(Result::unwrap).collect();
//! assert_eq!(first, [2, 3, 5, 7, 11, 13, 17, 19]);
//! ```
#![forbid(unsafe_code)]

mod arithmetic;
mod congruence;
mod count;
mod ecm;
mod factor;
mod fractions;
mod order;
mod powers;
mod primality;
mod proof;
mod roots;
mod sieve;
mod siqs;
mod strong;
mod word;

pub use arithmetic::{
    divisor_count, divisor_sigma, divisors, moebius, partitions, primorial, reduced_totient,
    totient, unsorted_divisors,
};
pub use congruence::solve_congruences;
pub use count::{nth_prime, prime_count};
pub use factor::{factor, factor_probable, factor_to_limit};
pub use fractions::{
    ContinuedFraction, Convergents, Egyptian, continued_fraction, egyptian_fraction,
};
pub use order::{
    discrete_log, is_primitive_root, multiplicative_order, nthroot_mod, primitive_root,
};
pub use powers::{multiplicity, multiplicity_in_factorial, perfect_power};
pub use primality::{
    Primality, next_prime_word, next_probable_prime, previous_prime_word, previous_probable_prime,
    primality, probable_primality,
};
pub use proof::{is_prime, next_prime, previous_prime};
pub use roots::{is_quad_residue, quadratic_residues, sqrt_mod};
pub use sieve::Primes;
pub use word::factor_word;
