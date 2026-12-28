//! The rings that Python can use. The list at the end of this file is the only one.

use sorrel_base::{Error, Result};
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_matrix::{Entries, Matrices, Matrix};
use sorrel_poly::PolyRing;
use sorrel_ring::{
    Integers, LongPrimeField, LongResiduesModN, PrimeField, Rationals, ResiduesModN, Ring,
};
use std::sync::Arc;

/// An element together with its ring. The ring is shared, never copied.
#[derive(Clone, Debug)]
pub struct Element<R: Ring> {
    pub ring: Arc<R>,
    pub value: R::Element,
}

/// A matrix together with the ring of its entries.
#[derive(Clone, Debug)]
pub struct MatrixOver<R: Ring> {
    pub ring: Arc<R>,
    pub matrix: Matrix<R::Element>,
}

impl<R: Listed> Element<R> {
    /// Another element of the same ring, ready for Python.
    pub fn with(&self, value: R::Element) -> Value {
        R::keep(Element { ring: Arc::clone(&self.ring), value })
    }
}

impl<R: Listed> MatrixOver<R> {
    /// All matrices over this ring, which know how to compute.
    pub fn space(&self) -> Matrices<R> {
        Matrices::new((*self.ring).clone())
    }

    /// Another matrix over the same ring, ready for Python.
    pub fn with(&self, matrix: Matrix<R::Element>) -> AnyMatrix {
        R::keep_matrix(MatrixOver { ring: Arc::clone(&self.ring), matrix })
    }

    /// An element of the ring of the entries, ready for Python.
    pub fn entry(&self, value: R::Element) -> Value {
        R::keep(Element { ring: Arc::clone(&self.ring), value })
    }
}

/// A ring on the list. Python holds rings, elements and matrices of all kinds as one type each. This is
/// the way from the type of one ring to these and back.
pub trait Listed: Entries {
    fn any(ring: Arc<Self>) -> AnyRing;
    fn keep(element: Element<Self>) -> Value;
    fn find(value: &Value) -> Option<&Element<Self>>;
    fn keep_matrix(matrix: MatrixOver<Self>) -> AnyMatrix;
    fn find_matrix(matrix: &AnyMatrix) -> Option<&MatrixOver<Self>>;
    /// The polynomials in one variable over this ring.
    fn polynomials(&self, variable: &str) -> Result<AnyRing>;
}

macro_rules! rings {
    ($($name:ident $polys:ident: $ring:ty,)*) => {
        /// One of the rings on the list.
        #[derive(Clone, Debug)]
        pub enum AnyRing {
            $($name(Arc<$ring>), $polys(Arc<PolyRing<$ring>>),)*
        }

        /// An element of one of these rings.
        #[derive(Clone, Debug)]
        pub enum Value {
            $($name(Element<$ring>), $polys(Element<PolyRing<$ring>>),)*
        }

        /// A matrix over one of these rings.
        #[derive(Clone, Debug)]
        pub enum AnyMatrix {
            $($name(MatrixOver<$ring>), $polys(MatrixOver<PolyRing<$ring>>),)*
        }

        $(
            impl Listed for $ring {
                listed!($name);
                fn polynomials(&self, variable: &str) -> Result<AnyRing> {
                    Ok(AnyRing::$polys(Arc::new(PolyRing::new(self.clone(), variable))))
                }
            }
            impl Listed for PolyRing<$ring> {
                listed!($polys);
                fn polynomials(&self, variable: &str) -> Result<AnyRing> {
                    let both = format!("polynomials in both {} and {variable}", self.variable());
                    Err(Error::unsupported(both))
                }
            }
        )*
    };
}

macro_rules! listed {
    ($name:ident) => {
        fn any(ring: Arc<Self>) -> AnyRing {
            AnyRing::$name(ring)
        }
        fn keep(element: Element<Self>) -> Value {
            Value::$name(element)
        }
        fn find(value: &Value) -> Option<&Element<Self>> {
            if let Value::$name(element) = value { Some(element) } else { None }
        }
        fn keep_matrix(matrix: MatrixOver<Self>) -> AnyMatrix {
            AnyMatrix::$name(matrix)
        }
        fn find_matrix(matrix: &AnyMatrix) -> Option<&MatrixOver<Self>> {
            if let AnyMatrix::$name(matrix) = matrix { Some(matrix) } else { None }
        }
    };
}

/// Runs the same code for whichever ring a value is from: `each!(Value, value, x => f(x))`. The first
/// argument is the type of the value, which may be a reference.
macro_rules! each {
    ($type:ident, $value:expr, $x:ident => $body:expr) => {
        match $value {
            $crate::rings::$type::Integers($x) => $body,
            $crate::rings::$type::Rationals($x) => $body,
            $crate::rings::$type::ResiduesModN($x) => $body,
            $crate::rings::$type::LongResiduesModN($x) => $body,
            $crate::rings::$type::PrimeField($x) => $body,
            $crate::rings::$type::LongPrimeField($x) => $body,
            $crate::rings::$type::SmallField($x) => $body,
            $crate::rings::$type::ExtensionField($x) => $body,
            $crate::rings::$type::LongExtensionField($x) => $body,
            other => $crate::rings::each_poly!($type, other, $x => $body, unreachable!()),
        }
    };
}

/// The same for polynomials alone. Anything else gets the last argument.
macro_rules! each_poly {
    ($type:ident, $value:expr, $x:ident => $body:expr, $other:expr) => {
        match $value {
            $crate::rings::$type::IntegerPolys($x) => $body,
            $crate::rings::$type::RationalPolys($x) => $body,
            $crate::rings::$type::ResiduePolys($x) => $body,
            $crate::rings::$type::LongResiduePolys($x) => $body,
            $crate::rings::$type::PrimeFieldPolys($x) => $body,
            $crate::rings::$type::LongPrimeFieldPolys($x) => $body,
            $crate::rings::$type::SmallFieldPolys($x) => $body,
            $crate::rings::$type::ExtensionFieldPolys($x) => $body,
            $crate::rings::$type::LongExtensionFieldPolys($x) => $body,
            _ => $other,
        }
    };
}
pub(crate) use {each, each_poly};

// Each line has a ring of numbers and names for it and for its polynomials. A new ring also needs a line
// in the two macros above, where the compiler asks for it.
rings! {
    Integers IntegerPolys: Integers,
    Rationals RationalPolys: Rationals,
    ResiduesModN ResiduePolys: ResiduesModN,
    LongResiduesModN LongResiduePolys: LongResiduesModN,
    PrimeField PrimeFieldPolys: PrimeField,
    LongPrimeField LongPrimeFieldPolys: LongPrimeField,
    SmallField SmallFieldPolys: SmallField,
    ExtensionField ExtensionFieldPolys: ExtensionField<PrimeField>,
    LongExtensionField LongExtensionFieldPolys: ExtensionField<LongPrimeField>,
}
