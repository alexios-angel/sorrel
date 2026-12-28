//! Lattices of integer vectors: reduction by the algorithm of Lenstra, Lenstra and Lovász with a
//! proof for every result, and the Hermite and Smith normal forms.
//!
//! A lattice is given by the rows of an integer matrix, which span it. [`lll`] finds a reduced basis,
//! which has short and nearly orthogonal rows, and [`is_reduced`] proves whether a basis is reduced.
//! [`hermite_form`] gives the only basis of a lattice in Hermite normal form, so that two lattices
//! are equal if and only if their forms are, and [`smith_form`] the diagonal matrix that a matrix
//! becomes by changes of its rows and of its columns that can be undone.
//!
//! ```
//! use sorrel_base::Limits;
//! use sorrel_int::Integer;
//! use sorrel_lattice::{Parameters, lll};
//! use sorrel_matrix::Matrix;
//! // The rows (x, 1, 0) and (y, 0, 1) for x = 1000 and y = 1001.
//! let a = Matrix::new(2, 3, [1000, 1, 0, 1001, 0, 1].map(Integer::from).to_vec())?;
//! let b = lll(&a, &Parameters::default(), &Limits::none())?;
//! assert_eq!(b.row(0), [1, -1, 1].map(Integer::from));
//! # Ok::<(), sorrel_base::Error>(())
//! ```
#![forbid(unsafe_code)]

mod doubles;
mod exact;
mod float;
mod hermite;
mod lll;
mod proof;
mod smith;
#[cfg(test)]
mod tests;

pub use hermite::{hermite_form, hermite_form_transform};
pub use lll::{
    Parameters, is_reduced, is_reduced_with_removal, lll, lll_transform, lll_with_removal,
};
pub use smith::{invariant_factors, smith_form, smith_form_transform};
