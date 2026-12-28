//! Matrices over any ring.
//!
//! A [`Matrix`] is plain data, and [`Matrices`] computes with those over one ring. How a determinant is
//! found depends on the ring, which each one says in [`Entries`].
//!
//! ```
//! use sorrel_base::Limits;
//! use sorrel_matrix::{Matrices, Matrix};
//! use sorrel_ring::ZZ;
//! let a = Matrix::new(2, 2, [2, 1, 1, 3].map(sorrel_int::Integer::from).to_vec()).unwrap();
//! assert_eq!(Matrices::new(ZZ).determinant(&a, &Limits::none()), Ok(5.into()));
//! ```
#![forbid(unsafe_code)]

#[doc(hidden)]
pub mod elimination;
mod entries;
mod fractions;
mod general;
mod integers;
mod lifting;
mod matrices;
mod matrix;
#[cfg(test)]
mod tests;

pub use entries::{Echelon, Entries};
pub use matrices::Matrices;
pub use matrix::Matrix;

/// The examples in the README use every crate up to this one.
#[cfg(doctest)]
#[doc = include_str!("../../../README.md")]
struct Readme;
