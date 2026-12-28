//! The fast loops of Sorrel. Everything here works on plain lists of 64-bit words.
#![forbid(unsafe_code)]

mod bits;
mod convolution;
mod generated;
mod matrix;
mod modulus;
mod montgomery;
mod prime;
#[cfg(test)]
mod testing;
mod transform;

pub use convolution::{Digits, multiply_digits, multiply_integers, multiply_mod};
pub use matrix::multiply_matrices;
pub use modulus::{Fixed, Modulus};
pub use montgomery::Montgomery;
pub use prime::{is_prime, jacobi, primitive_root};
