//! What Python sees of Sorrel. This is the only crate that knows Python.
//!
//! A value is one element together with its ring, for one of the rings in `rings.rs`. A call looks once
//! which ring it is, and then runs code that was compiled for that ring.

// The same lines run for elements of all types, and only some of them can be copied.
#![allow(clippy::clone_on_copy)]

mod arrays;
mod convert;
mod element;
mod entries;
mod errors;
mod expression;
mod factor;
mod gpu;
mod integer;
mod matrix;
mod numbers;
mod operators;
mod poly;
mod polynomial;
mod processor;
mod rational;
mod ring;
mod rings;
mod several;
mod work;

use pyo3::prelude::*;

/// The compiled half of the package.
#[pymodule]
mod _native {
    use super::{Bound, PyModule, PyResult};

    #[pymodule_export]
    use crate::element::PyElement;
    #[pymodule_export]
    use crate::errors::{LimitReached, Unsupported};
    #[pymodule_export]
    use crate::expression::{PyExpr, PySymbol, call_function, in_order, read_expression};
    #[pymodule_export]
    use crate::factor::{PyFactorization, cyclotomic_poly};
    #[pymodule_export]
    use crate::gpu::PyGpu;
    #[pymodule_export]
    use crate::integer::PyInteger;
    #[pymodule_export]
    use crate::matrix::PyMatrix;
    #[pymodule_export]
    use crate::poly::{
        factor_lists, in_lowest_terms, polynomial_expression, polynomial_ring, read_polynomials,
        with_places,
    };
    #[pymodule_export]
    use crate::polynomial::PyPolynomial;
    #[pymodule_export]
    use crate::processor::{best_build, build};
    #[pymodule_export]
    use crate::rational::PyRational;
    #[pymodule_export]
    use crate::ring::{PyRing, finite_field, integers_modulo};
    #[pymodule_export]
    use crate::several::PyMPolynomial;

    #[pymodule_init]
    fn init(module: &Bound<'_, PyModule>) -> PyResult<()> {
        crate::expression::add_constants(module)?;
        crate::ring::add_constants(module)
    }
}
