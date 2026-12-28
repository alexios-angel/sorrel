//! Kernels that tools/kernels.py wrote.
//!
//! The lanes are the elements of small arrays. The compiler turns whole arrays into vector
//! instructions, so the code spells out one array for each step.

pub(crate) mod matrix;
