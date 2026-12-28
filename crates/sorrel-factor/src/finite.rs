//! Factoring over finite fields.

use crate::distinct::distinct_degrees;
use crate::equal::equal_degrees;
use crate::factorization::Factorization;
use crate::square_free::square_free_finite;
use sorrel_base::{Limits, Random, Result};
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_int::Integer;
use sorrel_poly::{Coefficients, PolyRing};
use sorrel_ring::{Field, LongPrimeField, PrimeField, Ring};

/// Where the random numbers start, so that the same question always takes the same way.
pub(crate) const SEED: u64 = 0x5eed_f00d;

/// A finite field, with what factoring needs to know about it.
pub trait FiniteField: Field + Coefficients + Ring<Element: Ord> {
    /// An element chosen by random numbers.
    ///
    /// ```
    /// use sorrel_base::Random;
    /// use sorrel_factor::FiniteField;
    /// use sorrel_ring::PrimeField;
    /// assert!(PrimeField::new(7).unwrap().random_element(&mut Random::new(1)) < 7);
    /// ```
    fn random_element(&self, random: &mut Random) -> Self::Element;
}

impl FiniteField for PrimeField {
    fn random_element(&self, random: &mut Random) -> u64 {
        random.word() % self.modulus().value()
    }
}

impl FiniteField for LongPrimeField {
    fn random_element(&self, random: &mut Random) -> Integer {
        let count = self.modulus().bits().div_ceil(64) + 1;
        self.integer(&Integer::from_digits(false, &random.digits(count, 0)))
    }
}

impl FiniteField for SmallField {
    fn random_element(&self, random: &mut Random) -> u16 {
        // 0 stands for 0, and i + 1 for the power i of the generator, so every number below the size
        // is an element.
        let size = self.size().to_usize().unwrap_or(1);
        u16::try_from(random.below(size)).unwrap_or(0)
    }
}

impl<F: FiniteField> FiniteField for ExtensionField<F> {
    fn random_element(&self, random: &mut Random) -> Vec<F::Element> {
        let base = self.ring().base();
        self.element(&(0..self.degree()).map(|_| base.random_element(random)).collect::<Vec<_>>())
    }
}

/// The factorisation of a polynomial over a finite field.
pub(crate) fn factor_finite<F: FiniteField>(
    ring: &PolyRing<F>,
    f: &[F::Element],
    limits: &Limits,
) -> Result<Factorization<F>> {
    let Some(top) = f.last() else {
        return Ok(Factorization::new(ring.base().zero(), Vec::new()));
    };
    let mut random = Random::new(SEED);
    let mut factors = Vec::new();
    for (part, exponent) in square_free_finite(ring, &ring.monic(f), limits)? {
        for (degree, product) in distinct_degrees(ring, &part, false, limits)? {
            let each = equal_degrees(ring, product, degree, &mut random, limits)?;
            factors.extend(each.into_iter().map(|factor| (factor, exponent)));
        }
    }
    Ok(Factorization::new(top.clone(), factors))
}

/// The square-free factorisation of a polynomial over a finite field.
pub(crate) fn square_free_of<F: FiniteField>(
    ring: &PolyRing<F>,
    f: &[F::Element],
    limits: &Limits,
) -> Result<Factorization<F>> {
    let Some(top) = f.last() else {
        return Ok(Factorization::new(ring.base().zero(), Vec::new()));
    };
    let parts = square_free_finite(ring, &ring.monic(f), limits)?;
    Ok(Factorization::by_exponents(top.clone(), parts))
}

/// Whether a polynomial over a finite field has no factors but constants and itself times constants.
pub(crate) fn is_irreducible_finite<F: FiniteField>(
    ring: &PolyRing<F>,
    f: &[F::Element],
    limits: &Limits,
) -> Result<bool> {
    if f.len() <= 1 {
        return Ok(false);
    }
    let f = ring.monic(f);
    if ring.gcd(&f, &ring.derivative(&f), limits)?.len() > 1 {
        return Ok(false);
    }
    let parts = distinct_degrees(ring, &f, true, limits)?;
    Ok(matches!(parts.as_slice(), [(degree, _)] if *degree + 1 == f.len()))
}
