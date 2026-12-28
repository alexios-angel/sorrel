//! Which algorithm is used for which ring.

use crate::{Matrices, Matrix, fractions, general, integers};
use sorrel_base::{Error, Limits, Result};
use sorrel_finite::{ExtensionField, PolyResiduesModF, SmallField};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::{Coefficients, PolyRing};
use sorrel_ring::{
    Field, Integers, LongPrimeField, LongResiduesModN, PrimeField, Rationals, ResiduesModN, Ring,
};

/// A matrix of which each row starts with a 1, further to the right than in the row above, and with
/// zeros above and below. Rows without any entry come last.
#[derive(Clone, Debug, PartialEq)]
pub struct Echelon<E> {
    /// All of its rows.
    pub matrix: Matrix<E>,
    /// The column of the first 1 in each row that has one.
    pub pivots: Vec<usize>,
}

/// A ring that knows how to reduce matrices over it. The best way depends on the ring: over a finite
/// field all entries stay small, while over the integers most of the work is done modulo primes.
///
/// These functions are for [`Matrices`], which checks the shapes first. What a ring can't do is an
/// error that says so. The versions here are right for every commutative ring.
pub trait Entries: Ring {
    /// The determinant of a square matrix.
    fn matrix_determinant(
        &self,
        a: &Matrix<Self::Element>,
        limits: &Limits,
    ) -> Result<Self::Element> {
        let constant = general::charpoly(self, a, limits)?.swap_remove(0);
        Ok(if a.rows() % 2 == 0 { constant } else { self.negate(&constant) })
    }

    /// The determinant of x - a from the constant coefficient on, for a square matrix.
    fn matrix_charpoly(
        &self,
        a: &Matrix<Self::Element>,
        limits: &Limits,
    ) -> Result<Vec<Self::Element>> {
        general::charpoly(self, a, limits)
    }

    /// The inverse of a square matrix.
    fn matrix_inverse(
        &self,
        a: &Matrix<Self::Element>,
        limits: &Limits,
    ) -> Result<Matrix<Self::Element>> {
        general::inverse(&Matrices::new(self.clone()), a, limits)
    }

    /// The number of independent rows.
    fn matrix_rank(&self, _: &Matrix<Self::Element>, _: &Limits) -> Result<usize> {
        Err(Error::unsupported("the rank of a matrix over this ring"))
    }

    /// The reduced echelon form.
    fn matrix_echelon(
        &self,
        _: &Matrix<Self::Element>,
        _: &Limits,
    ) -> Result<Echelon<Self::Element>> {
        Err(Error::unsupported("the echelon form of a matrix over a ring that is not a field"))
    }

    /// The only x with a * x = b.
    fn matrix_solve(
        &self,
        _: &Matrix<Self::Element>,
        _: &Matrix<Self::Element>,
        _: &Limits,
    ) -> Result<Matrix<Self::Element>> {
        Err(Error::unsupported("solving equations over a ring that is not a field"))
    }
}

impl Entries for ResiduesModN {}
impl Entries for LongResiduesModN {}
impl<F: Field + Coefficients> Entries for PolyResiduesModF<F> {}
impl<R: Ring> Entries for PolyRing<R> {}

/// Lets a field reduce matrices by elimination, which is best when every element takes the same room.
/// Another crate can do this for a field of its own, if it uses `sorrel-base` too:
///
/// ```ignore
/// sorrel_matrix::by_elimination!([] MyField);
/// ```
#[macro_export]
macro_rules! by_elimination {
    ($([$($generic:tt)*] $field:ty),*) => {$(
        impl $($generic)* $crate::Entries for $field {
            fn matrix_determinant(
                &self,
                a: &$crate::Matrix<Self::Element>,
                limits: &::sorrel_base::Limits,
            ) -> ::sorrel_base::Result<Self::Element> {
                $crate::elimination::determinant(self, a.clone(), limits)
            }
            fn matrix_charpoly(
                &self,
                a: &$crate::Matrix<Self::Element>,
                limits: &::sorrel_base::Limits,
            ) -> ::sorrel_base::Result<Vec<Self::Element>> {
                $crate::elimination::charpoly(self, a, limits)
            }
            fn matrix_inverse(
                &self,
                a: &$crate::Matrix<Self::Element>,
                limits: &::sorrel_base::Limits,
            ) -> ::sorrel_base::Result<$crate::Matrix<Self::Element>> {
                $crate::elimination::inverse(self, a, limits)
            }
            fn matrix_rank(&self, a: &$crate::Matrix<Self::Element>, limits: &::sorrel_base::Limits) -> ::sorrel_base::Result<usize> {
                $crate::elimination::rank(self, a, limits)
            }
            fn matrix_echelon(
                &self,
                a: &$crate::Matrix<Self::Element>,
                limits: &::sorrel_base::Limits,
            ) -> ::sorrel_base::Result<$crate::Echelon<Self::Element>> {
                $crate::elimination::echelon(self, a, limits)
            }
            fn matrix_solve(
                &self,
                a: &$crate::Matrix<Self::Element>,
                b: &$crate::Matrix<Self::Element>,
                limits: &::sorrel_base::Limits,
            ) -> ::sorrel_base::Result<$crate::Matrix<Self::Element>> {
                $crate::elimination::solve(self, a, b, limits)
            }
        }
    )*};
}

by_elimination!(
    [] PrimeField, [] LongPrimeField, [] SmallField,
    [<F: Field + Coefficients>] ExtensionField<F>
);

/// The error of a system of equations, for somebody who asked for an inverse.
pub(crate) fn no_inverse(error: Error) -> Error {
    match error {
        Error::NotInvertible(_) => Error::NotInvertible("the matrix has no inverse".into()),
        other => other,
    }
}

impl Entries for Integers {
    fn matrix_determinant(&self, a: &Matrix<Integer>, limits: &Limits) -> Result<Integer> {
        integers::determinant(a, limits)
    }
    fn matrix_charpoly(&self, a: &Matrix<Integer>, limits: &Limits) -> Result<Vec<Integer>> {
        integers::charpoly(a, limits)
    }
    fn matrix_inverse(&self, a: &Matrix<Integer>, limits: &Limits) -> Result<Matrix<Integer>> {
        integers::inverse(a, limits)
    }
    fn matrix_rank(&self, a: &Matrix<Integer>, limits: &Limits) -> Result<usize> {
        integers::rank(a, limits)
    }
}

impl Entries for Rationals {
    fn matrix_determinant(&self, a: &Matrix<Fraction>, limits: &Limits) -> Result<Fraction> {
        fractions::determinant(a, limits)
    }
    fn matrix_charpoly(&self, a: &Matrix<Fraction>, limits: &Limits) -> Result<Vec<Fraction>> {
        fractions::charpoly(a, limits)
    }
    fn matrix_inverse(&self, a: &Matrix<Fraction>, limits: &Limits) -> Result<Matrix<Fraction>> {
        let identity = Matrices::new(*self).identity(a.rows())?;
        fractions::solve(a, &identity, limits).map_err(no_inverse)
    }
    fn matrix_rank(&self, a: &Matrix<Fraction>, limits: &Limits) -> Result<usize> {
        integers::rank(&fractions::whole_rows(a)?.0, limits)
    }
    fn matrix_echelon(&self, a: &Matrix<Fraction>, limits: &Limits) -> Result<Echelon<Fraction>> {
        integers::echelon(&fractions::whole_rows(a)?.0, limits)
    }
    fn matrix_solve(
        &self,
        a: &Matrix<Fraction>,
        b: &Matrix<Fraction>,
        limits: &Limits,
    ) -> Result<Matrix<Fraction>> {
        fractions::solve(a, b, limits)
    }
}
