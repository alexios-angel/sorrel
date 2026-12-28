//! What factoring gives: a unit and the factors with their exponents.

use sorrel_base::{Limits, Result};
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::Ring;

/// A polynomial as a unit times powers of polynomials that have no factors of their own.
///
/// Over a finite field each factor has 1 as its highest coefficient. Over the integers and the fractions each
/// factor has integer coefficients without a common divisor and a highest coefficient above zero, and
/// the unit takes the rest. The factors come in a fixed order, the one of SymPy: by degree, then by
/// exponent, then by their coefficients from the highest one down. The parts of a square-free
/// factorisation come by their exponents, which differ.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_factor::factor;
/// use sorrel_poly::PolyRing;
/// use sorrel_ring::{PrimeField, Ring};
/// let ring = PolyRing::new(PrimeField::new(7).unwrap(), "x");
/// let f = ring.from_integers([-6, 0, 6]);
/// let factors = factor(&ring, &f, &Limits::none()).unwrap();
/// assert_eq!(factors.unit, 6);
/// assert_eq!(factors.factors, [(vec![1, 1], 1), (vec![6, 1], 1)]);
/// assert_eq!(factors.product(&ring, &Limits::none()), Ok(f));
/// ```
#[derive(Clone, PartialEq, Debug)]
pub struct Factorization<R: Ring> {
    /// What is left when the factors are taken out: a constant.
    pub unit: R::Element,
    /// The factors without factors of their own, each with its exponent.
    pub factors: Vec<(Poly<R>, usize)>,
}

impl<R: Ring<Element: Ord>> Factorization<R> {
    /// The factors in their fixed order.
    pub(crate) fn new(unit: R::Element, mut factors: Vec<(Poly<R>, usize)>) -> Factorization<R> {
        factors.sort_by(|(f, i), (g, j)| {
            let by_size = f.len().cmp(&g.len()).then(i.cmp(j));
            by_size.then_with(|| f.iter().rev().cmp(g.iter().rev()))
        });
        Factorization { unit, factors }
    }

    /// The parts of a square-free factorisation in their fixed order.
    pub(crate) fn by_exponents(
        unit: R::Element,
        mut parts: Vec<(Poly<R>, usize)>,
    ) -> Factorization<R> {
        parts.sort_by_key(|(_, exponent)| *exponent);
        Factorization { unit, factors: parts }
    }
}

impl<R: Ring> Factorization<R> {
    /// The unit times all factors to their powers.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_factor::Factorization;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::{PrimeField, Ring};
    /// let ring = PolyRing::new(PrimeField::new(5).unwrap(), "x");
    /// let factors = Factorization { unit: 2, factors: vec![(ring.from_integers([1, 1]), 2)] };
    /// assert_eq!(factors.product(&ring, &Limits::none()), Ok(ring.from_integers([2, 4, 2])));
    /// ```
    pub fn product(&self, ring: &PolyRing<R>, limits: &Limits) -> Result<Poly<R>> {
        let mut product = ring.constant(self.unit.clone());
        for (factor, exponent) in &self.factors {
            let exponent = u64::try_from(*exponent).unwrap_or(u64::MAX);
            let power = ring.power_within(factor, exponent, limits)?;
            product = ring.multiply(&product, &power, limits)?;
        }
        Ok(product)
    }
}
