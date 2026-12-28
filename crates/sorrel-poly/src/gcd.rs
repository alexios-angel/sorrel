//! Common divisors and resultants.
//!
//! Over a field, Euclid's algorithm is right. For long polynomials the highest coefficients decide the
//! first half of all quotients, and a recursive call for them is faster (Thull and Yap, "A unified
//! approach to HGCD algorithms for polynomials and integers", 1990).

use crate::divide::PolyDivisor;
use crate::ring::{Poly, PolyRing};
use sorrel_base::{Limits, Result};
use sorrel_ring::{Domain, Field, LongPrimeField, PrimeField, Ring};

/// Below this many coefficients, the steps are done one by one in a recursive call.
const HALF_BY_STEPS: usize = 60;
/// Below this many coefficients, the steps are done one by one until the end.
const ALL_BY_STEPS: usize = 180;

/// A ring that knows how to find common divisors of polynomials over it. The best way depends on the
/// ring: over the integers, the plain method of Euclid would drown in long numbers.
pub trait Coefficients: Domain {
    /// The greatest common divisor in the form that this ring prefers: with 1 as its highest coefficient
    /// over a field, and with a highest coefficient above zero over the integers.
    fn gcd_polys(
        &self,
        a: &[Self::Element],
        b: &[Self::Element],
        limits: &Limits,
    ) -> Result<Vec<Self::Element>>;

    /// The resultant, which is zero exactly when both have a common factor.
    fn resultant_polys(
        &self,
        a: &[Self::Element],
        b: &[Self::Element],
        limits: &Limits,
    ) -> Result<Self::Element>;

    /// `[g, s, t]` with the greatest common divisor `g = s * a + t * b`, over a field.
    fn extended_gcd_polys(
        &self,
        a: &[Self::Element],
        b: &[Self::Element],
        limits: &Limits,
    ) -> Result<[Vec<Self::Element>; 3]>
    where
        Self: Field,
    {
        field_extended_gcd(self, a, b, limits)
    }
}

/// Fields for which nothing is better than the general way.
macro_rules! by_euclid {
    ($($field:ty),*) => {$(
        impl Coefficients for $field {
            fn gcd_polys(
                &self,
                a: &[Self::Element],
                b: &[Self::Element],
                limits: &Limits,
            ) -> Result<Vec<Self::Element>> {
                field_gcd(self, a, b, limits)
            }
            fn resultant_polys(
                &self,
                a: &[Self::Element],
                b: &[Self::Element],
                limits: &Limits,
            ) -> Result<Self::Element> {
                field_resultant(self, a, b, limits)
            }
        }
    )*};
}

by_euclid!(PrimeField, LongPrimeField);

/// Some steps of Euclid's algorithm: (a, b) before them is the matrix times (a, b) after them.
struct Steps<R: Ring> {
    matrix: [[Poly<R>; 2]; 2],
    /// The determinant is -1 after an odd number of steps.
    is_odd: bool,
    after: [Poly<R>; 2],
}

/// `a * b + c`.
fn mul_add<R: Ring>(
    ring: &PolyRing<R>,
    a: &Poly<R>,
    b: &Poly<R>,
    c: &Poly<R>,
    limits: &Limits,
) -> Result<Poly<R>> {
    Ok(ring.add(&ring.multiply(a, b, limits)?, c))
}

/// Everything above the coefficient at `place`, without zeros at the top, which there are none of.
fn above<T: Clone>(a: &[T], place: usize) -> Vec<T> {
    a.get(place..).unwrap_or(&[]).to_vec()
}

impl<R: Field> Steps<R> {
    fn none(ring: &PolyRing<R>, a: Poly<R>, b: Poly<R>) -> Steps<R> {
        let (zero, one) = (ring.zero(), ring.one());
        Steps { matrix: [[one.clone(), zero.clone()], [zero, one]], is_odd: false, after: [a, b] }
    }

    /// What the steps make of other polynomials: the inverse of the matrix times (x, y).
    fn apply(
        &self,
        ring: &PolyRing<R>,
        [x, y]: [&Poly<R>; 2],
        limits: &Limits,
    ) -> Result<[Poly<R>; 2]> {
        let [[m00, m01], [m10, m11]] = &self.matrix;
        let difference = |a: &Poly<R>, x: &Poly<R>, b: &Poly<R>, y: &Poly<R>| -> Result<Poly<R>> {
            let (plus, minus) = (ring.multiply(a, x, limits)?, ring.multiply(b, y, limits)?);
            Ok(if self.is_odd { ring.sub(&minus, &plus) } else { ring.sub(&plus, &minus) })
        };
        Ok([difference(m11, x, m01, y)?, difference(m00, y, m10, x)?])
    }

    /// Now `after` is what the steps make of two polynomials, of which only the coefficients from `place`
    /// on were used to find them.
    fn extend(
        &mut self,
        ring: &PolyRing<R>,
        [a, b]: [&Poly<R>; 2],
        place: usize,
        limits: &Limits,
    ) -> Result<()> {
        let low = |x: &Poly<R>| ring.trim(x[..x.len().min(place)].to_vec());
        let below = self.apply(ring, [&low(a), &low(b)], limits)?;
        for (high, low) in self.after.iter_mut().zip(below) {
            let mut moved = vec![ring.base().zero(); if high.is_empty() { 0 } else { place }];
            moved.append(high);
            *high = ring.add(&moved, &low);
        }
        Ok(())
    }

    /// One division: (a, b) becomes (b, a - quotient * b).
    fn step(&mut self, ring: &PolyRing<R>, limits: &Limits) -> Result<()> {
        let [a, b] = &mut self.after;
        let (quotient, rest) = ring.div_rem_by_unit(a, b, limits)?;
        *a = std::mem::replace(b, rest);
        self.is_odd = !self.is_odd;
        for [first, second] in &mut self.matrix {
            let next = mul_add(ring, first, &quotient, second, limits)?;
            *second = std::mem::replace(first, next);
        }
        Ok(())
    }

    /// Adds the steps that were done after these.
    fn then(self, ring: &PolyRing<R>, next: Steps<R>, limits: &Limits) -> Result<Steps<R>> {
        let [[a, b], [c, d]] = &next.matrix;
        let row = |[x, y]: &[Poly<R>; 2]| -> Result<[Poly<R>; 2]> {
            Ok([
                mul_add(ring, x, a, &ring.multiply(y, c, limits)?, limits)?,
                mul_add(ring, x, b, &ring.multiply(y, d, limits)?, limits)?,
            ])
        };
        let matrix = [row(&self.matrix[0])?, row(&self.matrix[1])?];
        Ok(Steps { matrix, is_odd: self.is_odd != next.is_odd, after: next.after })
    }
}

/// The steps until b has at most half as many coefficients as a had. `a` has to be longer than `b`.
fn half<R: Field>(ring: &PolyRing<R>, a: Poly<R>, b: Poly<R>, limits: &Limits) -> Result<Steps<R>> {
    let middle = a.len() / 2;
    if b.len() <= middle || a.len() < HALF_BY_STEPS {
        let mut steps = Steps::none(ring, a, b);
        while steps.after[1].len() > middle {
            steps.step(ring, limits)?;
        }
        return Ok(steps);
    }
    limits.check()?;
    let mut first = half(ring, above(&a, middle), above(&b, middle), limits)?;
    first.extend(ring, [&a, &b], middle, limits)?;
    if first.after[1].len() <= middle {
        return Ok(first);
    }
    first.step(ring, limits)?;
    let [a, b] = &first.after;
    let place = 2 * middle + 1 - a.len();
    let mut second = half(ring, above(a, place), above(b, place), limits)?;
    second.extend(ring, [a, b], place, limits)?;
    first.then(ring, second, limits)
}

/// Two polynomials on their way through Euclid's algorithm.
struct Pair<R: Ring> {
    numbers: [Poly<R>; 2],
    /// How often the first of the original polynomials is in each number, if anybody asked.
    cofactors: Option<[Poly<R>; 2]>,
}

impl<R: Field> Pair<R> {
    /// Many steps at once for long polynomials of about the same length, or else a single division.
    fn round(self, ring: &PolyRing<R>, limits: &Limits) -> Result<Pair<R>> {
        let [a, b] = self.numbers;
        if b.len() >= ALL_BY_STEPS && a.len() > b.len() && 3 * b.len() > 2 * a.len() {
            let steps = half(ring, a, b, limits)?;
            let cofactors = match &self.cofactors {
                Some([x, y]) => Some(steps.apply(ring, [x, y], limits)?),
                None => None,
            };
            return Ok(Pair { numbers: steps.after, cofactors });
        }
        let (quotient, rest) = ring.div_rem_by_unit(&a, &b, limits)?;
        let cofactors = match self.cofactors {
            Some([x, y]) => {
                let next = ring.sub(&x, &ring.multiply(&quotient, &y, limits)?);
                Some([y, next])
            }
            None => None,
        };
        Ok(Pair { numbers: [b, rest], cofactors })
    }

    /// Goes on until the second number is zero. The first one is the common divisor then.
    fn finish(mut self, ring: &PolyRing<R>, limits: &Limits) -> Result<Pair<R>> {
        while !self.numbers[1].is_empty() {
            limits.check()?;
            self = self.round(ring, limits)?;
        }
        Ok(self)
    }
}

/// The greatest common divisor over a field, with 1 as its highest coefficient.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_poly::field_gcd;
/// use sorrel_ring::PrimeField;
/// let field = PrimeField::new(7).unwrap();
/// // x^2 - 1 and x^2 + 2 x + 1
/// assert_eq!(field_gcd(&field, &[6, 0, 1], &[1, 2, 1], &Limits::none()), Ok(vec![1, 1]));
/// ```
pub fn field_gcd<R: Field>(
    field: &R,
    a: &[R::Element],
    b: &[R::Element],
    limits: &Limits,
) -> Result<Poly<R>> {
    let ring = PolyRing::new(field.clone(), "x");
    let pair = Pair { numbers: [a.to_vec(), b.to_vec()], cofactors: None };
    let [common, _] = pair.finish(&ring, limits)?.numbers;
    Ok(ring.monic(&common))
}

/// The resultant over a field: the product of all differences between a root of `a` and a root of `b`,
/// times powers of the highest coefficients.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_poly::field_resultant;
/// use sorrel_ring::PrimeField;
/// let field = PrimeField::new(7).unwrap();
/// // The roots of x^2 - 1 are 1 and -1, and x - 3 has the root 3: (1 - 3) (-1 - 3) = 8.
/// assert_eq!(field_resultant(&field, &[6, 0, 1], &[4, 1], &Limits::none()), Ok(1));
/// ```
pub fn field_resultant<R: Field>(
    field: &R,
    a: &[R::Element],
    b: &[R::Element],
    limits: &Limits,
) -> Result<R::Element> {
    let ring = PolyRing::new(field.clone(), "x");
    let (mut a, mut b) = (a.to_vec(), b.to_vec());
    let mut result = field.one();
    if a.is_empty() || b.is_empty() {
        return Ok(field.zero());
    }
    while b.len() > 1 {
        limits.check()?;
        let divisor = PolyDivisor::new(&ring, &b, a.len(), limits)?;
        let rest = divisor.remainder(&ring, &a, limits)?;
        if rest.is_empty() {
            return Ok(field.zero());
        }
        // Each root of b gives the same value in a and in the remainder.
        if (a.len() - 1) * (b.len() - 1) % 2 == 1 {
            result = field.negate(&result);
        }
        let top = field.power(&b[b.len() - 1], (a.len() - rest.len()) as u64);
        result = field.mul(&result, &top);
        a = std::mem::replace(&mut b, rest);
    }
    Ok(field.mul(&result, &field.power(&b[0], a.len() as u64 - 1)))
}

impl<R: Coefficients> PolyRing<R> {
    /// The greatest common divisor. Over a field its highest coefficient is 1, and over the integers it is
    /// above zero.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let (f, g) = (ring.from_integers([-4, 0, 4]), ring.from_integers([2, 4, 2]));
    /// assert_eq!(ring.gcd(&f, &g, &Limits::none()), Ok(ring.from_integers([2, 2])));
    /// ```
    pub fn gcd(&self, a: &[R::Element], b: &[R::Element], limits: &Limits) -> Result<Poly<R>> {
        self.base().gcd_polys(a, b, limits)
    }

    /// The resultant, which is zero exactly when both have a common factor.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let (f, g) = (ring.from_integers([-1, 0, 1]), ring.from_integers([-3, 1]));
    /// assert_eq!(ring.resultant(&f, &g, &Limits::none()), Ok(Integer::from(8)));
    /// ```
    pub fn resultant(
        &self,
        a: &[R::Element],
        b: &[R::Element],
        limits: &Limits,
    ) -> Result<R::Element> {
        self.base().resultant_polys(a, b, limits)
    }

    /// The discriminant, which is zero exactly when a root is a multiple one.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let f = ring.from_integers([-1, -1, 1]);
    /// assert_eq!(ring.discriminant(&f, &Limits::none()), Ok(Integer::from(5)));
    /// ```
    pub fn discriminant(&self, f: &[R::Element], limits: &Limits) -> Result<R::Element> {
        let base = self.base();
        let (Some(top), degree @ 1..) = (f.last(), f.len().saturating_sub(1)) else {
            return Ok(base.zero());
        };
        let slope = self.derivative(f);
        let resultant = self.resultant(f, &slope, limits)?;
        // The derivative of some polynomials modulo p has a lower degree than it should have.
        let missing = degree - slope.len();
        let result = match missing {
            0 => base.divide(&resultant, top)?,
            _ => base.mul(&resultant, &base.power(top, missing as u64 - 1)),
        };
        Ok(if degree * (degree - 1) / 2 % 2 == 1 { base.negate(&result) } else { result })
    }
}

/// The greatest common divisor over a field, with 1 as its highest coefficient, and the two polynomials
/// that show it: `[g, s, t]` with `g = s * a + t * b`.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_poly::field_extended_gcd;
/// use sorrel_ring::PrimeField;
/// let field = PrimeField::new(7).unwrap();
/// // x^2 + 1 and x: 1 = 1 (x^2 + 1) - x x
/// let answer = field_extended_gcd(&field, &[1, 0, 1], &[0, 1], &Limits::none());
/// assert_eq!(answer, Ok([vec![1], vec![1], vec![0, 6]]));
/// ```
pub fn field_extended_gcd<R: Field>(
    field: &R,
    a: &[R::Element],
    b: &[R::Element],
    limits: &Limits,
) -> Result<[Poly<R>; 3]> {
    let ring = PolyRing::new(field.clone(), "x");
    let cofactors = Some([ring.one(), ring.zero()]);
    let pair = Pair { numbers: [a.to_vec(), b.to_vec()], cofactors }.finish(&ring, limits)?;
    let [common, _] = pair.numbers;
    let Some([s, _]) = pair.cofactors.filter(|_| !common.is_empty()) else {
        return Ok([ring.zero(), ring.zero(), ring.zero()]);
    };
    let unit = field.inverse(&common[common.len() - 1])?;
    let (common, s) = (ring.scaled(&common, &unit), ring.scaled(&s, &unit));
    if b.is_empty() {
        return Ok([common, s, ring.zero()]);
    }
    let left = ring.sub(&common, &ring.multiply(&s, a, limits)?);
    let (t, _) = ring.div_rem_by_unit(&left, b, limits)?;
    Ok([common, s, t])
}
