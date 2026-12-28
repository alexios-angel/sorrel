//! The finite fields GF(p^k).
//!
//! Such a field has the polynomials below degree k over GF(p) as its elements. They are multiplied
//! modulo a polynomial of degree k that has no factors. A [`SmallField`] keeps tables of its elements,
//! and an [`ExtensionField`] computes with the polynomials. The same works modulo a polynomial with
//! factors, but [`PolyResiduesModF`] is only a ring.
//!
//! ```
//! use sorrel_base::Limits;
//! use sorrel_finite::SmallField;
//! use sorrel_ring::Ring;
//! let field = SmallField::new(3, 2, "a", &Limits::none()).unwrap();
//! let a = field.generator();
//! assert_eq!(field.text(&field.mul(&a, &a)), "2*a + 1");
//! assert_eq!(field.power(&a, 8), field.one());
//! ```
#![forbid(unsafe_code)]

mod modulus;
mod products;
mod residues;
mod small;

pub use modulus::{find_modulus, is_irreducible};
pub use residues::{ExtensionField, PolyResidues, PolyResiduesModF};
pub use small::SmallField;
