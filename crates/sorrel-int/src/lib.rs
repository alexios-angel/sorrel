//! Integers of any size.
#![forbid(unsafe_code)]

mod digits;
mod integer;
mod montgomery;
#[cfg(test)]
mod testing;

pub use integer::Integer;
