//! Symbolic expressions: numbers, symbols, sums, products and powers.
//!
//! An expression keeps its simple form by itself, as in SymPy: equal terms are added up, and equal bases are
//! multiplied. Everything else, such as multiplying out, happens only on request.
//!
//! ```
//! use sorrel_base::Limits;
//! use sorrel_expr::Expr;
//!
//! let [x, y] = ["x", "y"].map(Expr::symbol);
//! let sum = x.plus(&y)?;
//! let square = sum.power(&Expr::integer(2), &Limits::none())?;
//! assert_eq!(square.to_string(), "(x + y)**2");
//! # Ok::<(), sorrel_base::Error>(())
//! ```
#![forbid(unsafe_code)]

mod cancel;
mod change;
mod collect;
mod expand;
mod factor;
mod facts;
mod fraction;
mod functions;
mod node;
mod order;
mod polynomials;
mod power;
mod print;
mod product;
mod read;
mod roots;
mod substitute;
mod sum;
mod together;

pub use cancel::lowest_terms;
pub use collect::{Change, Collect};
pub use expand::Hints;
pub use factor::{FactorList, Factoring};
pub use facts::Facts;
pub use functions::{absolute, binomial, call, factorial, fibonacci};
pub use node::{Constant, Expr, Kind, Product, Sum, Symbol};
pub use order::sorted;
pub use polynomials::{Polynomials, variable_names};
pub use read::Names;
