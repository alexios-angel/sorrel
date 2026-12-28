//! Polynomials over the fractions, by way of polynomials over the integers.

use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Limits, Result, unlimited};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::{Integers, Rationals, ZZ, common_denominator};

/// The numerators of a polynomial over the smallest common denominator, and this denominator.
pub(crate) fn numerators(f: &MPoly<Fraction>) -> (MPoly<Integer>, Integer) {
    let (coefficients, below) = common_denominator(&f.coefficients);
    (MPoly { words: f.words, monomials: f.monomials.clone(), coefficients }, below)
}

/// A polynomial with integers as coefficients, times a fraction that is not 0.
pub(crate) fn times_fraction(f: MPoly<Integer>, factor: &Fraction) -> Result<MPoly<Fraction>> {
    let (above, below) = (factor.numerator(), factor.denominator());
    let coefficients = f.coefficients.into_iter().map(|c| match below.is_one() {
        true => Ok(Fraction::from(c * above)),
        false => Fraction::new(c * above, below.clone()),
    });
    let coefficients = coefficients.collect::<Result<_>>()?;
    Ok(MPoly { words: f.words, monomials: f.monomials, coefficients })
}

/// The greatest common divisor of all coefficients, with the sign of the highest one, or 1 for the
/// polynomial 0.
pub(crate) fn content(f: &MPoly<Integer>) -> Integer {
    let mut common = Integer::ZERO;
    for c in &f.coefficients {
        common = common.gcd(c);
        if common.is_one() {
            break;
        }
    }
    match f.coefficients.first() {
        None => Integer::ONE,
        Some(first) if first.is_negative() => -common,
        Some(_) => common,
    }
}

impl MPolyRing<Integers> {
    /// The greatest common divisor of all coefficients, and the polynomial divided by it. For the
    /// polynomial 0 both are 0.
    ///
    /// ```
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([1, 0], (-4).into()), ([0, 1], 6.into())]).unwrap();
    /// let (content, rest) = ring.primitive_part(&f);
    /// assert_eq!((content, ring.text(&rest)), (2.into(), "-2*x + 3*y".into()));
    /// ```
    pub fn primitive_part(&self, f: &MPoly<Integer>) -> (Integer, MPoly<Integer>) {
        let content = if f.is_empty() { Integer::ZERO } else { content(f).abs() };
        let coefficients = f.coefficients.iter().map(|c| c.exact_quotient(&content)).collect();
        (content, MPoly { words: f.words, monomials: f.monomials.clone(), coefficients })
    }
}

impl MPolyRing<Rationals> {
    /// The largest fraction above zero for which the polynomial divided by it has integers as coefficients,
    /// and this quotient. For the polynomial 0 both are 0.
    ///
    /// ```
    /// use sorrel_int::Fraction;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{QQ, Ring};
    /// let ring = MPolyRing::new(QQ, ["x", "y"], Order::Lex).unwrap();
    /// let [a, b] = [Fraction::new(2, 3).unwrap(), Fraction::new(4, 9).unwrap()];
    /// let f = ring.from_terms([([1, 0], a), ([0, 1], b)]).unwrap();
    /// let (content, rest) = ring.primitive_part(&f);
    /// assert_eq!((content, ring.text(&rest)), (Fraction::new(2, 9).unwrap(), "3*x + 2*y".into()));
    /// ```
    pub fn primitive_part(&self, f: &MPoly<Fraction>) -> (Fraction, MPoly<Fraction>) {
        let (whole, below) = numerators(f);
        let (content, rest) = self.integers().primitive_part(&whole);
        let coefficients = rest.coefficients.into_iter().map(Fraction::from).collect();
        let rest = MPoly { words: rest.words, monomials: rest.monomials, coefficients };
        // A denominator is never 0.
        (unlimited(Fraction::new(content, below)), rest)
    }

    /// The ring with the same variables over the integers.
    pub(crate) fn integers(&self) -> MPolyRing<Integers> {
        self.with_base(ZZ)
    }

    /// The exact quotient. A polynomial whose coefficients have no common divisor divides one with integers
    /// as coefficients only if the quotient has integers as coefficients, too (the lemma of Gauss).
    pub(crate) fn divide_numerators(
        &self,
        a: &MPoly<Fraction>,
        b: &MPoly<Fraction>,
        limits: &Limits,
    ) -> Result<MPoly<Fraction>> {
        let ((a, below_a), (mut b, below_b)) = (numerators(a), numerators(b));
        let content = content(&b);
        if !content.is_one() {
            b.coefficients.iter_mut().for_each(|c| *c = c.exact_quotient(&content));
        }
        let quotient = self.integers().divide_exactly(&a, &b, limits)?;
        times_fraction(quotient, &Fraction::new(below_b, below_a * content)?)
    }

    /// A power.
    pub(crate) fn raise_numerators(
        &self,
        f: &MPoly<Fraction>,
        exponent: u64,
        limits: &Limits,
    ) -> Result<MPoly<Fraction>> {
        let (f, below) = numerators(f);
        let power = self.integers().raise(&f, exponent, limits)?;
        let below = below.power_within(exponent, limits)?;
        times_fraction(power, &Fraction::new(1, below)?)
    }
}
