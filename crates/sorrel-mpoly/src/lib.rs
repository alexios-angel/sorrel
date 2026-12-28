//! Polynomials in several variables over any ring.
//!
//! A polynomial is the sorted list of its terms. What can be done with it is a method of its ring, which
//! knows the variables and their order.
//!
//! ```
//! use sorrel_mpoly::{MPolyRing, Order};
//! use sorrel_ring::{QQ, Ring};
//! let ring = MPolyRing::new(QQ, ["x", "y"], Order::Lex).unwrap();
//! let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
//! let f = ring.power(&ring.add(&x, &y), 3);
//! assert_eq!(ring.text(&f), "x**3 + 3*x**2*y + 3*x*y**2 + y**3");
//! ```
#![forbid(unsafe_code)]

mod calculus;
mod divide;
mod evaluate;
mod exact;
mod factor;
mod gcd;
mod images;
mod interpolate;
mod lift;
mod multiply;
mod multivariate;
mod one_variable;
mod order;
mod packing;
mod power;
mod question;
mod ranges;
mod rationals;
mod resultant;
mod ring;
mod search;
mod shifts;
mod sums;
mod symmetric;
mod terms;
mod tree;
mod wang;

pub use divide::{Pair, Quotients};
pub use factor::Factorization;
pub use gcd::Divisors;
pub use multivariate::Multivariate;
pub use order::Order;
pub use ranges::{Key, Product, Terms};
pub use ring::{MPoly, MPolyRing};
pub use search::Points;
