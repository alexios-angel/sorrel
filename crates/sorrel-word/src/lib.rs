//! The fast loops of Sorrel. Everything here works on plain lists of 64-bit words.
#![forbid(unsafe_code)]

mod modulus;
mod prime;
#[cfg(test)]
mod testing;

pub use modulus::{Fixed, Modulus};
pub use prime::{is_prime, jacobi, primitive_root};
