//! Factoring polynomials in one variable over finite fields, the integers and the fractions.
//!
//! Every answer is proven: a factor that is returned has no factors of its own, and the factors
//! multiply out to the polynomial. Random numbers only decide how long the work takes.
//!
//! ```
//! use sorrel_base::Limits;
//! use sorrel_factor::factor;
//! use sorrel_poly::PolyRing;
//! use sorrel_ring::{PrimeField, Ring};
//! let ring = PolyRing::new(PrimeField::new(7).unwrap(), "x");
//! let f = ring.from_integers([-1, -1, 0, 0, 0, 1]);
//! let factors = factor(&ring, &f, &Limits::none()).unwrap();
//! let texts: Vec<_> = factors.factors.iter().map(|(g, _)| ring.text(g)).collect();
//! assert_eq!(texts, ["x**2 + 6*x + 3", "x**3 + x**2 + 5*x + 2"]);
//! ```
#![forbid(unsafe_code)]

mod compose;
mod cyclotomic;
mod distinct;
mod equal;
mod factorization;
mod finite;
mod hensel;
mod images;
mod integers;
mod knapsack;
mod rationals;
mod real_roots;
mod recombine;
mod roots;
mod square_free;
#[cfg(test)]
mod tests;

pub use cyclotomic::{cyclotomic, is_cyclotomic};
pub use factorization::Factorization;
pub use finite::FiniteField;
pub use real_roots::{Interval, RootSearch, count_real_roots, real_roots, refine_root};

use sorrel_base::{Limits, Result};
use sorrel_poly::{Coefficients, PolyRing};
use sorrel_ring::Ring;

/// A ring over which polynomials can be factored. The functions of this crate call these.
pub trait Factor: Coefficients + Ring<Element: Ord> {
    /// See [`factor`].
    fn factor_polys(
        ring: &PolyRing<Self>,
        f: &[Self::Element],
        limits: &Limits,
    ) -> Result<Factorization<Self>>;
    /// See [`square_free`].
    fn square_free_polys(
        ring: &PolyRing<Self>,
        f: &[Self::Element],
        limits: &Limits,
    ) -> Result<Factorization<Self>>;
    /// See [`roots`].
    fn roots_polys(
        ring: &PolyRing<Self>,
        f: &[Self::Element],
        limits: &Limits,
    ) -> Result<Vec<(Self::Element, usize)>>;
    /// See [`is_irreducible`].
    fn is_irreducible_poly(
        ring: &PolyRing<Self>,
        f: &[Self::Element],
        limits: &Limits,
    ) -> Result<bool>;
}

impl<F: FiniteField> Factor for F {
    fn factor_polys(
        ring: &PolyRing<F>,
        f: &[F::Element],
        limits: &Limits,
    ) -> Result<Factorization<F>> {
        finite::factor_finite(ring, f, limits)
    }
    fn square_free_polys(
        ring: &PolyRing<F>,
        f: &[F::Element],
        limits: &Limits,
    ) -> Result<Factorization<F>> {
        finite::square_free_of(ring, f, limits)
    }
    fn roots_polys(
        ring: &PolyRing<F>,
        f: &[F::Element],
        limits: &Limits,
    ) -> Result<Vec<(F::Element, usize)>> {
        roots::roots_finite(ring, f, limits)
    }
    fn is_irreducible_poly(ring: &PolyRing<F>, f: &[F::Element], limits: &Limits) -> Result<bool> {
        finite::is_irreducible_finite(ring, f, limits)
    }
}

/// The factors of a polynomial that have no factors of their own, with their exponents, and the unit
/// that is left. The polynomial 0 has the unit 0 and no factors.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_factor::factor;
/// use sorrel_poly::PolyRing;
/// use sorrel_ring::{PrimeField, Ring, ZZ};
/// let ring = PolyRing::new(PrimeField::new(5).unwrap(), "x");
/// let factors = factor(&ring, &ring.from_integers([2, 0, 2]), &Limits::none()).unwrap();
/// assert_eq!(factors.unit, 2);
/// assert_eq!(factors.factors, [(vec![2, 1], 1), (vec![3, 1], 1)]);
/// let ring = PolyRing::new(ZZ, "x");
/// let factors = factor(&ring, &ring.from_integers([4, 0, 0, 0, 1]), &Limits::none()).unwrap();
/// let texts: Vec<_> = factors.factors.iter().map(|(g, _)| ring.text(g)).collect();
/// assert_eq!(texts, ["x**2 - 2*x + 2", "x**2 + 2*x + 2"]);
/// ```
pub fn factor<R: Factor>(
    ring: &PolyRing<R>,
    f: &[R::Element],
    limits: &Limits,
) -> Result<Factorization<R>> {
    R::factor_polys(ring, f, limits)
}

/// The square-free factorisation f = u a_1 a_2^2 a_3^3 ..., as the unit u and the parts a_i that
/// aren't 1 with their exponents i, the lowest exponent first. The parts have no square factors and
/// nothing in common.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_factor::square_free;
/// use sorrel_poly::PolyRing;
/// use sorrel_ring::{PrimeField, Ring};
/// let ring = PolyRing::new(PrimeField::new(3).unwrap(), "x");
/// // (x + 1)^3 (x + 2) = x^4 + 2 x^3 + x + 2 modulo 3
/// let parts = square_free(&ring, &ring.from_integers([2, 1, 0, 2, 1]), &Limits::none()).unwrap();
/// assert_eq!(parts.factors, [(vec![2, 1], 1), (vec![1, 1], 3)]);
/// ```
pub fn square_free<R: Factor>(
    ring: &PolyRing<R>,
    f: &[R::Element],
    limits: &Limits,
) -> Result<Factorization<R>> {
    R::square_free_polys(ring, f, limits)
}

/// The roots in the ring of the coefficients, smallest first, each with its multiplicity. The
/// polynomial 0 is refused, since everything is a root of it.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_factor::roots;
/// use sorrel_poly::PolyRing;
/// use sorrel_ring::{PrimeField, Ring};
/// let ring = PolyRing::new(PrimeField::new(7).unwrap(), "x");
/// // (x - 1)^2 (x - 3) (x^2 + 1)
/// let f = ring.multiply(&ring.from_integers([-3, 7, -5, 1]), &ring.from_integers([1, 0, 1]), &Limits::none());
/// assert_eq!(roots(&ring, &f.unwrap(), &Limits::none()), Ok(vec![(1, 2), (3, 1)]));
/// ```
pub fn roots<R: Factor>(
    ring: &PolyRing<R>,
    f: &[R::Element],
    limits: &Limits,
) -> Result<Vec<(R::Element, usize)>> {
    R::roots_polys(ring, f, limits)
}

/// Whether a polynomial has no factors but units and itself times units. Constants have none, and
/// are not counted as such polynomials either. Over the integers, a common factor of the coefficients
/// doesn't count, as in SymPy: 2 x + 2 counts as such a polynomial.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_factor::is_irreducible;
/// use sorrel_poly::PolyRing;
/// use sorrel_ring::{PrimeField, Ring};
/// let ring = PolyRing::new(PrimeField::new(7).unwrap(), "x");
/// assert_eq!(is_irreducible(&ring, &ring.from_integers([1, 0, 1]), &Limits::none()), Ok(true));
/// assert_eq!(is_irreducible(&ring, &ring.from_integers([-1, 0, 1]), &Limits::none()), Ok(false));
/// assert_eq!(is_irreducible(&ring, &ring.from_integers([3]), &Limits::none()), Ok(false));
/// ```
pub fn is_irreducible<R: Factor>(
    ring: &PolyRing<R>,
    f: &[R::Element],
    limits: &Limits,
) -> Result<bool> {
    R::is_irreducible_poly(ring, f, limits)
}
