//! Fields that are small enough for tables of their elements.

use crate::modulus::{first_modulus, is_irreducible, prime_factors};
use crate::products::mul_side_by_side;
use sorrel_base::{Error, Limits, Result, unlimited};
use sorrel_int::Integer;
use sorrel_poly::{Coefficients, PolyDivisor, PolyRing, field_gcd, field_resultant};
use sorrel_ring::{Domain, Field, PrimeField, Ring, lists};
use std::sync::Arc;

/// From this many coefficients on, times the length of a product of two elements, a product of polynomials
/// becomes a single one modulo p. Below that, nothing is as fast as the tables.
const SIDE_BY_SIDE: usize = 64;

/// A field with at most 2^16 elements.
///
/// Every element except 0 is a power of one of them, g. The number that stands for g^i is i + 1, so a
/// product is a sum, and 0 is 0. For sums there is a table of 1 + g^i, because g^i + g^j is
/// g^i (1 + g^(j-i)) (Huber, "Some comments on Zech's logarithms", 1990).
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_finite::SmallField;
/// use sorrel_ring::Ring;
/// let field = SmallField::new(2, 8, "a", &Limits::none()).unwrap();
/// let a = field.generator();
/// assert_eq!(field.is_zero(&field.add(&a, &a)), true);
/// assert_eq!(field.mul(&a, &field.inverse(&a).unwrap()), field.one());
/// ```
#[derive(Clone, Debug)]
pub struct SmallField {
    ring: PolyRing<PrimeField>,
    modulus: Arc<[u64]>,
    has_standard_modulus: bool,
    /// The number of elements except 0.
    units: u32,
    tables: Arc<Tables>,
}

#[derive(Debug)]
struct Tables {
    /// The element for each polynomial, whose place is its value at p.
    elements: Vec<u16>,
    /// The same the other way round.
    places: Vec<u16>,
    /// 1 + g^i for each i.
    successors: Vec<u16>,
}

/// The number of elements, if that is not too much for this kind of field.
fn small_size(p: u64, degree: usize) -> Result<u32> {
    let size = u32::try_from(degree).ok().and_then(|degree| p.checked_pow(degree));
    let small = size.filter(|&size| size <= 1 << 16).and_then(|size| u32::try_from(size).ok());
    small.ok_or(Error::invalid("tables are only for fields with at most 2^16 elements"))
}

/// Whether all elements except 0 are powers of `g`.
fn is_primitive(
    ring: &PolyRing<PrimeField>,
    divisor: &PolyDivisor<PrimeField>,
    g: &[u64],
    units: u32,
    limits: &Limits,
) -> Result<bool> {
    for r in prime_factors(units.into()) {
        let exponent = Integer::from(u64::from(units) / r);
        if ring.is_one(&divisor.power(ring, g, &exponent, limits)?) {
            return Ok(false);
        }
    }
    Ok(!divisor.remainder(ring, g, limits)?.is_empty())
}

impl SmallField {
    /// The field with `p^degree` elements. Its generator, which gets this name, has all elements except 0
    /// as its powers. The modulus is always the same one for the same field.
    pub fn new(p: u64, degree: usize, name: &str, limits: &Limits) -> Result<SmallField> {
        let ring = PolyRing::new(PrimeField::new(p)?, name);
        let units = small_size(p, degree)? - 1;
        if degree == 0 {
            return Err(Error::invalid("the degree of a field has to be at least 1"));
        }
        let is_good = |f: &Vec<u64>| {
            let divisor = PolyDivisor::new(&ring, f, 2 * f.len(), limits)?;
            is_primitive(&ring, &divisor, &ring.generator(), units, limits)
        };
        let modulus = first_modulus(&ring, degree, p, is_good, limits)?;
        let field = SmallField::with_tables(ring, &modulus, units, limits)?;
        Ok(SmallField { has_standard_modulus: true, ..field })
    }

    /// The polynomials in this ring modulo one of them, which has to be free of factors.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_finite::SmallField;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::{PrimeField, Ring};
    /// let ring = PolyRing::new(PrimeField::new(3).unwrap(), "i");
    /// let field = SmallField::with_modulus(ring, &[1, 0, 1], &Limits::none()).unwrap();
    /// let i = field.generator();
    /// assert_eq!(field.mul(&i, &i), field.integer(&(-1).into()));
    /// ```
    pub fn with_modulus(
        ring: PolyRing<PrimeField>,
        modulus: &[u64],
        limits: &Limits,
    ) -> Result<SmallField> {
        let size = small_size(ring.base().modulus().value(), modulus.len().saturating_sub(1))?;
        if !is_irreducible(&ring, modulus, limits)? {
            return Err(Error::invalid(format!("{} has factors", ring.text(&modulus.to_vec()))));
        }
        SmallField::with_tables(ring, modulus, size - 1, limits)
    }

    fn with_tables(
        ring: PolyRing<PrimeField>,
        modulus: &[u64],
        units: u32,
        limits: &Limits,
    ) -> Result<SmallField> {
        let modulus: Arc<[u64]> = modulus.into();
        let tables = Arc::new(Tables::new(&ring, &modulus, units, limits)?);
        Ok(SmallField { ring, modulus, has_standard_modulus: false, units, tables })
    }

    /// The degree over the field with p elements.
    #[must_use]
    pub fn degree(&self) -> usize {
        self.modulus.len() - 1
    }

    /// The polynomials whose remainders are the elements.
    #[must_use]
    pub fn ring(&self) -> &PolyRing<PrimeField> {
        &self.ring
    }

    /// Whether the modulus is the one that [`SmallField::new`] finds.
    #[must_use]
    pub fn has_standard_modulus(&self) -> bool {
        self.has_standard_modulus
    }

    /// The polynomial that is 0 in this field.
    #[must_use]
    pub fn modulus(&self) -> &[u64] {
        &self.modulus
    }

    /// The variable of the polynomials, as an element.
    #[must_use]
    pub fn generator(&self) -> u16 {
        unlimited(self.element(&self.ring.generator()))
    }

    /// The element that a polynomial stands for.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_finite::SmallField;
    /// use sorrel_ring::Ring;
    /// let field = SmallField::new(5, 2, "a", &Limits::none()).unwrap();
    /// assert_eq!(field.text(&field.element(&[4, 3]).unwrap()), "3*a + 4");
    /// ```
    pub fn element(&self, f: &[u64]) -> Result<u16> {
        let rest = self.ring.div_rem_by_unit(f, &self.modulus, &Limits::none())?.1;
        Ok(self.tables.elements[place(&self.ring, &rest)])
    }

    /// The polynomial for an element, of the smallest degree.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_finite::SmallField;
    /// let field = SmallField::new(5, 2, "a", &Limits::none()).unwrap();
    /// assert_eq!(field.polynomial(field.generator()), [0, 1]);
    /// ```
    #[must_use]
    pub fn polynomial(&self, a: u16) -> Vec<u64> {
        let p = self.ring.base().modulus().value();
        let mut rest = self.tables.places.get(usize::from(a)).copied().map_or(0, u64::from);
        let mut f = Vec::with_capacity(self.degree());
        while rest > 0 {
            f.push(rest % p);
            rest /= p;
        }
        f
    }
}

/// The value of a polynomial at p, which is its place in the table.
fn place(ring: &PolyRing<PrimeField>, f: &[u64]) -> usize {
    let p = ring.base().modulus().value();
    f.iter().rev().fold(0, |sum, c| sum * p + c) as usize
}

impl Tables {
    fn new(
        ring: &PolyRing<PrimeField>,
        modulus: &[u64],
        units: u32,
        limits: &Limits,
    ) -> Result<Tables> {
        let divisor = PolyDivisor::new(ring, modulus, 2 * modulus.len(), limits)?;
        let g = Tables::primitive_element(ring, &divisor, units, limits)?;
        let mut elements = vec![0; units as usize + 1];
        let mut places = vec![0];
        let mut power = divisor.remainder(ring, &ring.one(), limits)?;
        for element in 1..=units as u16 {
            let place = place(ring, &power);
            elements[place] = element;
            places.push(place as u16);
            power = divisor.remainder(ring, &ring.multiply(&power, &g, limits)?, limits)?;
        }
        let p = ring.base().modulus().value() as usize;
        let successor = |&place: &u16| {
            let place = usize::from(place);
            elements[if place % p == p - 1 { place + 1 - p } else { place + 1 }]
        };
        let successors = places[1..].iter().map(successor).collect();
        Ok(Tables { elements, places, successors })
    }

    /// The variable, or the first other element of which all others are powers.
    fn primitive_element(
        ring: &PolyRing<PrimeField>,
        divisor: &PolyDivisor<PrimeField>,
        units: u32,
        limits: &Limits,
    ) -> Result<Vec<u64>> {
        let p = ring.base().modulus().value();
        let mut g = ring.generator();
        for number in 1..=u64::from(units) {
            if is_primitive(ring, divisor, &g, units, limits)? {
                return Ok(g);
            }
            let digits = std::iter::successors(Some(number), |n| Some(n / p));
            g = ring.trim(digits.take_while(|&n| n > 0).map(|n| n % p).collect());
        }
        match is_primitive(ring, divisor, &g, units, limits)? {
            true => Ok(g),
            false => Err(Error::invalid("the modulus has factors")),
        }
    }
}

impl PartialEq for SmallField {
    fn eq(&self, other: &SmallField) -> bool {
        self.ring == other.ring && self.modulus == other.modulus
    }
}

impl Ring for SmallField {
    type Element = u16;

    fn zero(&self) -> u16 {
        0
    }
    fn one(&self) -> u16 {
        1
    }
    fn integer(&self, n: &Integer) -> u16 {
        let place = self.ring.base().integer(n) as usize;
        self.tables.elements[place]
    }
    fn is_zero(&self, a: &u16) -> bool {
        *a == 0
    }
    #[inline]
    fn add(&self, a: &u16, b: &u16) -> u16 {
        if *a == 0 || *b == 0 {
            return a | b;
        }
        let (low, high) = if a < b { (a, b) } else { (b, a) };
        self.mul(low, &self.tables.successors[usize::from(high - low)])
    }
    fn sub(&self, a: &u16, b: &u16) -> u16 {
        self.add(a, &self.negate(b))
    }
    fn negate(&self, a: &u16) -> u16 {
        // -1 is g to half the number of units, except where 1 + 1 is 0.
        let is_even = self.units % 2 == 1;
        if is_even { *a } else { self.mul(a, &((self.units / 2) as u16 + 1)) }
    }
    #[inline]
    fn mul(&self, a: &u16, b: &u16) -> u16 {
        let sum = (u32::from(*a) + u32::from(*b)).wrapping_sub(1);
        let sum = if sum > self.units { sum.wrapping_sub(self.units) } else { sum };
        if *a == 0 || *b == 0 { 0 } else { sum as u16 }
    }
    fn divide(&self, a: &u16, b: &u16) -> Result<u16> {
        Ok(self.mul(a, &self.inverse(b)?))
    }
    #[inline]
    fn inverse(&self, a: &u16) -> Result<u16> {
        match *a {
            0 => Err(Error::DivisionByZero),
            1 => Ok(1),
            a => Ok((self.units + 2 - u32::from(a)) as u16),
        }
    }
    fn characteristic(&self) -> Integer {
        self.ring.characteristic()
    }
    fn size(&self) -> Integer {
        Integer::from(self.units) + 1
    }
    fn text(&self, a: &u16) -> String {
        self.ring.text(&self.polynomial(*a))
    }
    fn power(&self, a: &u16, exponent: u64) -> u16 {
        if *a == 0 {
            return u16::from(exponent == 0);
        }
        let units = u64::from(self.units);
        ((u64::from(*a) - 1) * (exponent % units) % units) as u16 + 1
    }
    fn mul_polys(&self, a: &[u16], b: &[u16], limits: &Limits) -> Result<Vec<u16>> {
        if a.len().min(b.len()) < SIDE_BY_SIDE * (2 * self.degree() - 1) {
            return lists::mul_polys(self, a, b, limits);
        }
        let write = |x: &u16, out: &mut [u64]| {
            let f = self.polynomial(*x);
            out[..f.len()].copy_from_slice(&f);
        };
        // Both halves of a product are in the table, and the upper one counts a^degree times.
        let degree = self.degree();
        let factor = self.element(&self.ring.moved_up(&self.ring.one(), degree))?;
        let half = |f: &[u64]| self.tables.elements[place(&self.ring, f)];
        let read = |places: &[u64]| {
            let (low, high) = places.split_at(places.len().min(degree));
            Ok(self.add(&half(low), &self.mul(&half(high), &factor)))
        };
        mul_side_by_side(self.ring.base(), degree, [a, b], write, read, limits)
    }
}

impl Domain for SmallField {}
impl Field for SmallField {}

impl Coefficients for SmallField {
    fn gcd_polys(&self, a: &[u16], b: &[u16], limits: &Limits) -> Result<Vec<u16>> {
        field_gcd(self, a, b, limits)
    }
    fn resultant_polys(&self, a: &[u16], b: &[u16], limits: &Limits) -> Result<u16> {
        field_resultant(self, a, b, limits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ExtensionField, products::check_products};
    use sorrel_base::Random;
    use sorrel_ring::laws;

    /// Both kinds of field have to agree.
    fn compare(p: u64, degree: usize, tries: usize) {
        let none = Limits::none();
        let field = SmallField::new(p, degree, "a", &none).unwrap();
        let other =
            ExtensionField::with_modulus(field.ring().clone(), field.modulus(), &none).unwrap();
        let size = field.units as usize + 1;
        let mut random = Random::new(p + degree as u64);
        for _ in 0..tries {
            let [a, b] = [0; 2].map(|_| random.below(size) as u16);
            let [f, g] = [a, b].map(|a| field.polynomial(a));
            assert_eq!(field.element(&f), Ok(a));
            assert_eq!(field.polynomial(field.add(&a, &b)), other.add(&f, &g));
            assert_eq!(field.polynomial(field.sub(&a, &b)), other.sub(&f, &g));
            assert_eq!(field.polynomial(field.mul(&a, &b)), other.mul(&f, &g));
            assert_eq!(field.divide(&a, &b).map(|a| field.polynomial(a)), other.divide(&f, &g));
            let exponent = random.word() >> random.below(64);
            assert_eq!(field.polynomial(field.power(&a, exponent)), other.power(&f, exponent));
        }
    }

    #[test]
    fn agrees_with_polynomials() {
        for (p, degree) in [(2, 1), (2, 2), (3, 1), (3, 2), (5, 2), (7, 3), (2, 8)] {
            compare(p, degree, 500);
        }
        for (p, degree) in [(2, 16), (3, 10), (251, 2), (65_521, 1)] {
            compare(p, degree, 200);
        }
    }

    #[test]
    fn is_a_field() {
        for (p, degree) in [(2, 1), (2, 2), (2, 4), (3, 1), (3, 2), (5, 2), (2, 16), (13, 3)] {
            let field = SmallField::new(p, degree, "a", &Limits::none()).unwrap();
            let size = field.units as usize + 1;
            let few: Vec<u16> = (0..size).step_by(size.div_ceil(12)).map(|a| a as u16).collect();
            laws::check(&field, &few).unwrap();
        }
    }

    #[test]
    fn long_polynomials() {
        for (p, degree) in [(2, 1), (2, 5), (3, 3), (5, 2), (251, 2), (2, 9)] {
            let field = SmallField::new(p, degree, "a", &Limits::none()).unwrap();
            let mut random = Random::new(p);
            let limit = SIDE_BY_SIDE * (2 * degree - 1);
            let mut element = || random.below(field.units as usize + 1) as u16;
            let list: Vec<u16> = (0..limit + 9).map(|_| element()).collect();
            let sizes = [(1, 50), (23, 31), (limit - 1, limit), (limit, limit), (limit, limit + 9)];
            check_products(&field, &list, &sizes);
        }
    }

    /// With this modulus the variable has only the order 4, so the tables need another element.
    #[test]
    fn a_modulus_whose_variable_is_not_primitive() {
        let ring = PolyRing::new(PrimeField::new(3).unwrap(), "i");
        let field = SmallField::with_modulus(ring, &[1, 0, 1], &Limits::none()).unwrap();
        let all: Vec<u16> = (0..9).collect();
        laws::check(&field, &all).unwrap();
        assert_eq!(field.power(&field.generator(), 4), 1);
        assert_eq!(field.text(&field.negate(&field.generator())), "2*i");
    }

    #[test]
    fn what_is_refused() {
        let new = |p, degree| SmallField::new(p, degree, "a", &Limits::none());
        assert!(new(2, 17).is_err() && new(2, 0).is_err() && new(4, 1).is_err());
        assert!(new(65_537, 1).is_err() && new(3, usize::MAX).is_err());
        let ring = PolyRing::new(PrimeField::new(3).unwrap(), "a");
        let with = |f: &[u64]| SmallField::with_modulus(ring.clone(), f, &Limits::none());
        assert!(with(&[2, 0, 1]).is_err() && with(&[]).is_err() && with(&[1]).is_err());
    }
}
