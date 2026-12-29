//! What Python sees of Sorrel. This is the only crate that knows Python.
//!
//! A value is one element together with its ring, for one of the rings in `rings.rs`. A call looks once
//! which ring it is, and then runs code that was compiled for that ring.

// The same lines run for elements of all types, and only some of them can be copied.
#![allow(clippy::clone_on_copy)]

mod arrays;
mod congruences;
mod convert;
mod element;
mod entries;
mod errors;
mod expression;
mod factor;
mod fractions;
mod gpu;
mod integer;
mod matrix;
mod numbers;
mod one_variable;
mod operators;
mod poly;
mod polynomial;
mod primes;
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
    use crate::congruences::{
        crt, discrete_log, is_primitive_root, is_quad_residue, jacobi_symbol, legendre_symbol,
        mod_inverse, n_order, nthroot_mod, primitive_root, quadratic_residues, solve_congruence,
        sqrt_mod,
    };
    #[pymodule_export]
    use crate::element::PyElement;
    #[pymodule_export]
    use crate::errors::{LimitReached, Unsupported};
    #[pymodule_export]
    use crate::expression::{PyExpr, PySymbol, call_function, in_order, read_expression};
    #[pymodule_export]
    use crate::factor::{PyFactorization, cyclotomic_poly};
    #[pymodule_export]
    use crate::fractions::{
        continued_fraction, continued_fraction_convergents, continued_fraction_iterator,
        continued_fraction_periodic, egyptian_fraction,
    };
    #[pymodule_export]
    use crate::gpu::PyGpu;
    #[pymodule_export]
    use crate::integer::PyInteger;
    #[pymodule_export]
    use crate::matrix::PyMatrix;
    #[pymodule_export]
    use crate::poly::{
        as_dense, factor_lists, in_lowest_terms, polynomial_expression, polynomial_ring,
        polynomial_terms, read_polynomials, truncated, with_places,
    };
    #[pymodule_export]
    use crate::polynomial::PyPolynomial;
    #[pymodule_export]
    use crate::primes::{
        Unproven, divisor_count, divisor_sigma, divisors, factorint, igcd, ilcm, integer_nthroot,
        is_square, isprime, mobius, multiplicity, multiplicity_in_factorial, nextprime,
        npartitions, perfect_power, prevprime, prime, primefactors, primepi, primerange, primorial,
        randprime, reduced_totient, totient,
    };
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
