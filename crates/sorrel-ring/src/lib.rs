//! What a ring is, and the rings that everything else is built on: the integers, the fractions, and
//! the integers modulo n.
//!
//! A ring is a small value that knows its modulus or its variable. An element is plain data, so a
//! matrix with a million entries modulo p stores p once.
//!
//! ```
//! use sorrel_ring::{PrimeField, Ring};
//! let field = PrimeField::new(7).unwrap();
//! let three = field.integer(&3.into());
//! assert_eq!(field.inverse(&three), Ok(5));
//! ```
#![forbid(unsafe_code)]

mod fraction_lists;
mod integer_lists;
pub mod laws;
pub mod lists;
mod long_residues;
mod numbers;
mod remainders;
mod residues;
mod ring;
mod text;

pub use fraction_lists::common_denominator;
pub use long_residues::{LongPrimeField, LongResidues, LongResiduesModN};
pub use numbers::{Integers, QQ, Rationals, ZZ};
pub use remainders::{Remainders, word_primes};
pub use residues::{Any, Kind, Prime, PrimeField, Residues, ResiduesModN};
pub use ring::{Domain, EuclideanDomain, Field, Ring};
pub use text::{power_text, sum_text};
