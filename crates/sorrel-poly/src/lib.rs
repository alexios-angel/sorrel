//! Polynomials in one variable over any ring.
//!
//! A polynomial is the list of its coefficients, from the constant one on, without zeros at the end.
//! What can be done with it is a method of its ring.
//!
//! ```
//! use sorrel_base::Limits;
//! use sorrel_poly::PolyRing;
//! use sorrel_ring::{EuclideanDomain, QQ, Ring};
//! let ring = PolyRing::new(QQ, "x");
//! let f = ring.from_integers([-1, 0, 1]);
//! let g = ring.from_integers([1, 2, 1]);
//! let [common, ..] = ring.extended_gcd(&f, &g, &Limits::none()).unwrap();
//! assert_eq!(ring.text(&common), "x + 1");
//! ```
#![forbid(unsafe_code)]

mod basic;
mod divide;
mod gcd;
mod integers;
mod points;
mod rationals;
mod ring;

pub use divide::PolyDivisor;
pub use gcd::{Coefficients, field_extended_gcd, field_gcd, field_resultant};
pub use ring::{Poly, PolyRing};
