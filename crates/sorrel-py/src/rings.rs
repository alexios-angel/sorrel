//! The rings that Python can use. The list at the end of this file is the only one.

use sorrel_base::{Error, Result};
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_matrix::{Entries, Matrices, Matrix};
use sorrel_mpoly::{MPolyRing, Order};
use sorrel_opencl::OnGpu;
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

/// The variables of a ring.
#[derive(Clone, PartialEq, Debug)]
pub enum Variables {
    None,
    /// A single one. A polynomial is the list of its coefficients.
    One(String),
    /// Any number of them. A polynomial is the list of its terms in this order.
    Several(Vec<String>, Order),
}

/// A ring on the list. Python holds rings, elements and matrices of all kinds as one type each. This is
/// the way from the type of one ring to these and back.
pub trait Listed: Entries {
    fn any(ring: Arc<Self>) -> AnyRing;
    fn keep(element: Element<Self>) -> Value;
    fn find(value: &Value) -> Option<&Element<Self>>;
    fn keep_matrix(matrix: MatrixOver<Self>) -> AnyMatrix;
    fn find_matrix(matrix: &AnyMatrix) -> Option<&MatrixOver<Self>>;
    /// The polynomials in these variables over this ring, or the ring itself if there are none.
    fn polynomials(&self, variables: &Variables) -> Result<AnyRing>;
}

macro_rules! rings {
    ($($name:ident $polys:ident $several:ident: $ring:ty,)*; $($alone:ident: $other:ty,)*) => {
        /// One of the rings on the list.
        #[derive(Clone, Debug)]
        pub enum AnyRing {
            $(
                $name(Arc<$ring>),
                $polys(Arc<PolyRing<$ring>>),
                $several(Arc<MPolyRing<$ring>>),
            )*
            $($alone(Arc<$other>),)*
        }

        /// An element of one of these rings.
        #[derive(Clone, Debug)]
        pub enum Value {
            $(
                $name(Element<$ring>),
                $polys(Element<PolyRing<$ring>>),
                $several(Element<MPolyRing<$ring>>),
            )*
            $($alone(Element<$other>),)*
        }

        /// A matrix over one of these rings.
        #[derive(Clone, Debug)]
        pub enum AnyMatrix {
            $(
                $name(MatrixOver<$ring>),
                $polys(MatrixOver<PolyRing<$ring>>),
                $several(MatrixOver<MPolyRing<$ring>>),
            )*
            $($alone(MatrixOver<$other>),)*
        }

        $(
            impl Listed for $ring {
                listed!($name);
                fn polynomials(&self, variables: &Variables) -> Result<AnyRing> {
                    let base = self.clone();
                    Ok(match variables {
                        Variables::None => Self::any(Arc::new(base)),
                        Variables::One(x) => AnyRing::$polys(Arc::new(PolyRing::new(base, x))),
                        Variables::Several(names, order) => {
                            AnyRing::$several(Arc::new(MPolyRing::new(base, names, *order)?))
                        }
                    })
                }
            }
            impl Listed for PolyRing<$ring> {
                listed!($polys);
                fn polynomials(&self, _: &Variables) -> Result<AnyRing> {
                    Err(no_tower())
                }
            }
            impl Listed for MPolyRing<$ring> {
                listed!($several);
                fn polynomials(&self, _: &Variables) -> Result<AnyRing> {
                    Err(no_tower())
                }
            }
        )*
        $(
            impl Listed for $other {
                listed!($alone);
                fn polynomials(&self, variables: &Variables) -> Result<AnyRing> {
                    match variables {
                        Variables::None => Ok(Self::any(Arc::new(self.clone()))),
                        _ => self.field().polynomials(variables),
                    }
                }
            }
        )*
    };
}

fn no_tower() -> Error {
    Error::unsupported("polynomials over polynomials")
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
            $crate::rings::$type::OnGpu($x) => $body,
            other => $crate::rings::each_poly!($type, other, $x => $body, {
                $crate::rings::each_several!($type, other, $x => $body, unreachable!())
            }),
        }
    };
}

/// The same for polynomials in one variable alone. Anything else gets the last argument.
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

/// The same for polynomials in several variables alone.
macro_rules! each_several {
    ($type:ident, $value:expr, $x:ident => $body:expr, $other:expr) => {
        match $value {
            $crate::rings::$type::IntegerSeveral($x) => $body,
            $crate::rings::$type::RationalSeveral($x) => $body,
            $crate::rings::$type::ResidueSeveral($x) => $body,
            $crate::rings::$type::LongResidueSeveral($x) => $body,
            $crate::rings::$type::PrimeFieldSeveral($x) => $body,
            $crate::rings::$type::LongPrimeFieldSeveral($x) => $body,
            $crate::rings::$type::SmallFieldSeveral($x) => $body,
            $crate::rings::$type::ExtensionFieldSeveral($x) => $body,
            $crate::rings::$type::LongExtensionFieldSeveral($x) => $body,
            _ => $other,
        }
    };
}
pub(crate) use {each, each_poly, each_several};

// Each line has a ring of numbers and names for it, for its polynomials in one variable, and for those in
// several. After the semicolon are fields whose polynomials are those of another field. A new ring also needs
// a line in the three macros above, where the compiler asks for it.
rings! {
    Integers IntegerPolys IntegerSeveral: Integers,
    Rationals RationalPolys RationalSeveral: Rationals,
    ResiduesModN ResiduePolys ResidueSeveral: ResiduesModN,
    LongResiduesModN LongResiduePolys LongResidueSeveral: LongResiduesModN,
    PrimeField PrimeFieldPolys PrimeFieldSeveral: PrimeField,
    LongPrimeField LongPrimeFieldPolys LongPrimeFieldSeveral: LongPrimeField,
    SmallField SmallFieldPolys SmallFieldSeveral: SmallField,
    ExtensionField ExtensionFieldPolys ExtensionFieldSeveral: ExtensionField<PrimeField>,
    LongExtensionField LongExtensionFieldPolys LongExtensionFieldSeveral: ExtensionField<LongPrimeField>,
    ;
    OnGpu: OnGpu,
}
