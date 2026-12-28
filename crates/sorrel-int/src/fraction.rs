//! Fractions of integers.

use crate::Integer;
use sorrel_base::{Error, Limits, Result, unlimited};
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::str::FromStr;

/// A fraction in lowest terms, with a denominator above zero.
///
/// ```
/// use sorrel_int::Fraction;
/// let half = Fraction::new(2, 4).unwrap();
/// assert_eq!((&half + &half).to_string(), "1");
/// assert_eq!((&half * &half).to_string(), "1/4");
/// ```
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Fraction {
    numerator: Integer,
    denominator: Integer,
}

impl Fraction {
    /// The fraction 0.
    pub const ZERO: Fraction = Fraction { numerator: Integer::ZERO, denominator: Integer::ONE };
    /// The fraction 1.
    pub const ONE: Fraction = Fraction { numerator: Integer::ONE, denominator: Integer::ONE };

    /// Divides two integers.
    ///
    /// ```
    /// use sorrel_int::Fraction;
    /// assert_eq!(Fraction::new(3, -6).unwrap().to_string(), "-1/2");
    /// assert!(Fraction::new(1, 0).is_err());
    /// ```
    pub fn new(numerator: impl Into<Integer>, denominator: impl Into<Integer>) -> Result<Fraction> {
        let (numerator, denominator) = (numerator.into(), denominator.into());
        if denominator.is_zero() {
            return Err(Error::DivisionByZero);
        }
        let common = numerator.gcd(&denominator);
        let common = if denominator.is_negative() { -common } else { common };
        Ok(Fraction {
            numerator: divide(numerator, &common),
            denominator: divide(denominator, &common),
        })
    }

    /// A fraction whose parts have no common factor, with a denominator above zero. Neither is checked.
    #[must_use]
    pub fn from_reduced_parts(numerator: Integer, denominator: Integer) -> Fraction {
        debug_assert!(!denominator.is_negative() && numerator.gcd(&denominator).is_one());
        Fraction { numerator, denominator }
    }

    /// The number above the line.
    #[must_use]
    #[inline]
    pub fn numerator(&self) -> &Integer {
        &self.numerator
    }

    /// The number below the line, which is always above zero.
    #[must_use]
    #[inline]
    pub fn denominator(&self) -> &Integer {
        &self.denominator
    }

    /// Whether this is 0.
    #[must_use]
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    /// Whether this is below 0.
    #[must_use]
    pub fn is_negative(&self) -> bool {
        self.numerator.is_negative()
    }

    /// The integer that this is, if it is one.
    ///
    /// ```
    /// use sorrel_int::{Fraction, Integer};
    /// assert_eq!(Fraction::new(6, 3).unwrap().to_integer(), Some(&Integer::from(2)));
    /// assert_eq!(Fraction::new(1, 3).unwrap().to_integer(), None);
    /// ```
    #[must_use]
    pub fn to_integer(&self) -> Option<&Integer> {
        self.denominator.is_one().then_some(&self.numerator)
    }

    /// The largest integer that is not above this.
    ///
    /// ```
    /// use sorrel_int::{Fraction, Integer};
    /// assert_eq!(Fraction::new(-1, 2).unwrap().floor(), Integer::from(-1));
    /// ```
    #[must_use]
    pub fn floor(&self) -> Integer {
        // The denominator is never zero.
        self.numerator.div_rem(&self.denominator).map_or(Integer::ZERO, |(quotient, _)| quotient)
    }

    /// The fraction without its sign.
    #[must_use]
    pub fn abs(&self) -> Fraction {
        Fraction { numerator: self.numerator.abs(), denominator: self.denominator.clone() }
    }

    /// One divided by this.
    ///
    /// ```
    /// use sorrel_int::Fraction;
    /// assert_eq!(Fraction::new(-2, 3).unwrap().inverse(), Fraction::new(-3, 2));
    /// assert!(Fraction::ZERO.inverse().is_err());
    /// ```
    pub fn inverse(&self) -> Result<Fraction> {
        let (numerator, denominator) = (self.denominator.clone(), self.numerator.clone());
        match () {
            () if self.is_zero() => Err(Error::DivisionByZero),
            () if self.is_negative() => {
                Ok(Fraction { numerator: -numerator, denominator: -denominator })
            }
            () => Ok(Fraction { numerator, denominator }),
        }
    }

    /// The quotient of two fractions.
    ///
    /// ```
    /// use sorrel_int::Fraction;
    /// let (a, b) = (Fraction::new(1, 2).unwrap(), Fraction::new(3, 4).unwrap());
    /// assert_eq!(a.divide(&b), Fraction::new(2, 3));
    /// ```
    pub fn divide(&self, other: &Fraction) -> Result<Fraction> {
        Ok(self * &other.inverse()?)
    }

    /// The fraction to a power. A negative exponent needs an inverse.
    ///
    /// ```
    /// use sorrel_int::Fraction;
    /// assert_eq!(Fraction::new(2, 3).unwrap().power(-2), Fraction::new(9, 4));
    /// ```
    pub fn power(&self, exponent: i64) -> Result<Fraction> {
        let base = if exponent < 0 { self.inverse()? } else { self.clone() };
        base.power_within(exponent.unsigned_abs(), &Limits::none())
    }

    /// The fraction to a power, or an error if a limit was reached.
    pub fn power_within(&self, exponent: u64, limits: &Limits) -> Result<Fraction> {
        Ok(Fraction {
            numerator: self.numerator.power_within(exponent, limits)?,
            denominator: self.denominator.power_within(exponent, limits)?,
        })
    }

    /// The product, or an error if a limit was reached.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Fraction;
    /// let (a, b) = (Fraction::new(2, 3).unwrap(), Fraction::new(3, 4).unwrap());
    /// assert_eq!(a.multiply(&b, &Limits::none()), Fraction::new(1, 2));
    /// ```
    pub fn multiply(&self, other: &Fraction, limits: &Limits) -> Result<Fraction> {
        // The fractions are in lowest terms, so only these two pairs can have common factors.
        let left = self.numerator.gcd_within(&other.denominator, limits)?;
        let right = other.numerator.gcd_within(&self.denominator, limits)?;
        let quotient = |x: &Integer, by: &Integer| divide(x.clone(), by);
        let above = [quotient(&self.numerator, &left), quotient(&other.numerator, &right)];
        let below = [quotient(&self.denominator, &right), quotient(&other.denominator, &left)];
        Ok(Fraction {
            numerator: above[0].multiply(&above[1], limits)?,
            denominator: below[0].multiply(&below[1], limits)?,
        })
    }

    /// The nearest floating-point number, or an infinite one.
    ///
    /// ```
    /// use sorrel_int::Fraction;
    /// assert_eq!(Fraction::new(1, 3).unwrap().to_f64(), 1.0 / 3.0);
    /// ```
    #[must_use]
    pub fn to_f64(&self) -> f64 {
        let (above, below) = (self.numerator.abs(), &self.denominator);
        // The answer is a whole number of units below 2^53. No unit is smaller than 2^-1074.
        let mut unit = (above.bits() as i64 - below.bits() as i64 - 53).max(-1074);
        loop {
            let (up, down) = ((-unit).max(0) as usize, unit.max(0) as usize);
            let count = nearest(&(&above << up), &(below << down));
            if count.compare_sizes(&Integer::from(1i64 << 53)).is_le() {
                // In two steps, because the unit itself can be too small or too large.
                let half = (unit / 2).min(1024) as i32;
                let size = count.to_f64() * f64::powi(2.0, half);
                let size = size * f64::powi(2.0, (unit.min(2048) as i32) - half);
                return if self.is_negative() { -size } else { size };
            }
            unit += 1;
        }
    }

    /// The nearest integer. Between two that are equally near, it is the even one.
    ///
    /// ```
    /// use sorrel_int::{Fraction, Integer};
    /// assert_eq!(Fraction::new(5, 2).unwrap().round(), Integer::from(2));
    /// assert_eq!(Fraction::new(-8, 3).unwrap().round(), Integer::from(-3));
    /// ```
    #[must_use]
    pub fn round(&self) -> Integer {
        nearest(&self.numerator, &self.denominator)
    }

    /// The fraction that a floating-point number is exactly.
    ///
    /// ```
    /// use sorrel_int::Fraction;
    /// assert_eq!(Fraction::from_f64(0.75), Fraction::new(3, 4));
    /// assert!(Fraction::from_f64(f64::INFINITY).is_err());
    /// ```
    pub fn from_f64(x: f64) -> Result<Fraction> {
        let mut places = 0;
        let mut x = x;
        // Every finite one is a whole number of 2^-1074.
        while x.is_finite() && x.fract() != 0.0 {
            x *= 2.0;
            places += 1;
        }
        Fraction::new(Integer::from_f64(x)?, &Integer::ONE << places)
    }

    /// The sum of all `a[i] * b[i]`.
    ///
    /// ```
    /// use sorrel_int::Fraction;
    /// let list = [1, 2, 3].map(|n| Fraction::new(1, n).unwrap());
    /// assert_eq!(Ok(Fraction::dot(&list, &list)), Fraction::new(49, 36));
    /// ```
    #[must_use]
    pub fn dot(a: &[Fraction], b: &[Fraction]) -> Fraction {
        let products = |i: usize| &a[i] * &b[i];
        sum_of(0..a.len().min(b.len()), &products)
    }
}

/// The integer nearest to a quotient whose divisor is above zero, or the even one of two.
fn nearest(above: &Integer, below: &Integer) -> Integer {
    let Ok((quotient, rest)) = above.div_rem(below) else { return Integer::ZERO };
    let is_more = match (&rest + &rest).cmp(below) {
        Ordering::Less => false,
        Ordering::Equal => !quotient.is_even(),
        Ordering::Greater => true,
    };
    if is_more { quotient + 1 } else { quotient }
}

/// The sum of many fractions. Adding up halves of the list keeps the numbers short for most of the time.
fn sum_of(range: std::ops::Range<usize>, term: &impl Fn(usize) -> Fraction) -> Fraction {
    match range.len() {
        0 => Fraction::ZERO,
        1 => term(range.start),
        count => {
            let middle = range.start + count / 2;
            sum_of(range.start..middle, term) + sum_of(middle..range.end, term)
        }
    }
}

/// The quotient by a divisor, which is often one.
#[inline]
fn divide(x: Integer, divisor: &Integer) -> Integer {
    if divisor.is_one() { x } else { x.exact_quotient(divisor) }
}

/// The sum or the difference. A common factor of the denominators is found first, because then the
/// numbers in the second gcd are short (Knuth, "The Art of Computer Programming", volume 2, 1997, on
/// rational arithmetic).
fn combine(a: &Fraction, b: &Fraction, is_difference: bool) -> Fraction {
    let sign = |x: Integer| if is_difference { -x } else { x };
    if a.denominator == b.denominator {
        let sum = &a.numerator + sign(b.numerator.clone());
        return reduce(sum, a.denominator.clone(), &a.denominator);
    }
    let common = a.denominator.gcd(&b.denominator);
    if common.is_one() {
        let mut numerator = &a.numerator * &b.denominator;
        let other = sign(b.numerator.clone());
        numerator.add_product(&other, &a.denominator);
        return Fraction { numerator, denominator: &a.denominator * &b.denominator };
    }
    let (left, right) =
        (a.denominator.exact_quotient(&common), b.denominator.exact_quotient(&common));
    let mut numerator = &a.numerator * &right;
    numerator.add_product(&sign(b.numerator.clone()), &left);
    reduce(numerator, left * &b.denominator, &common)
}

/// Brings a fraction to lowest terms, when only factors of `suspect` can be common ones.
fn reduce(numerator: Integer, denominator: Integer, suspect: &Integer) -> Fraction {
    if suspect.is_one() {
        return Fraction { numerator, denominator };
    }
    let common = numerator.gcd(suspect);
    Fraction { numerator: divide(numerator, &common), denominator: divide(denominator, &common) }
}

impl<'a> Mul<&'a Fraction> for &'a Fraction {
    type Output = Fraction;
    fn mul(self, other: &Fraction) -> Fraction {
        unlimited(self.multiply(other, &Limits::none()))
    }
}

impl<'a> Add<&'a Fraction> for &'a Fraction {
    type Output = Fraction;
    fn add(self, other: &Fraction) -> Fraction {
        combine(self, other, false)
    }
}

impl<'a> Sub<&'a Fraction> for &'a Fraction {
    type Output = Fraction;
    fn sub(self, other: &Fraction) -> Fraction {
        combine(self, other, true)
    }
}

/// The same operators for numbers that are given away.
macro_rules! by_value {
    ($($trait:ident $name:ident $assign_trait:ident $assign:ident),*) => {$(
        impl $trait<Fraction> for Fraction {
            type Output = Fraction;
            fn $name(self, other: Fraction) -> Fraction {
                (&self).$name(&other)
            }
        }
        impl $assign_trait<&Fraction> for Fraction {
            fn $assign(&mut self, other: &Fraction) {
                *self = (&*self).$name(other);
            }
        }
    )*};
}

by_value!(Add add AddAssign add_assign, Sub sub SubAssign sub_assign, Mul mul MulAssign mul_assign);

impl Neg for Fraction {
    type Output = Fraction;
    fn neg(self) -> Fraction {
        Fraction { numerator: -self.numerator, denominator: self.denominator }
    }
}

impl From<Integer> for Fraction {
    fn from(numerator: Integer) -> Fraction {
        Fraction { numerator, denominator: Integer::ONE }
    }
}

impl From<i64> for Fraction {
    fn from(numerator: i64) -> Fraction {
        Fraction::from(Integer::from(numerator))
    }
}

impl PartialOrd for Fraction {
    fn partial_cmp(&self, other: &Fraction) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Fraction {
    fn cmp(&self, other: &Fraction) -> Ordering {
        if self.denominator == other.denominator {
            return self.numerator.cmp(&other.numerator);
        }
        (&self.numerator * &other.denominator).cmp(&(&other.numerator * &self.denominator))
    }
}

impl fmt::Display for Fraction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.to_integer() {
            Some(integer) => integer.fmt(f),
            None => write!(f, "{}/{}", self.numerator, self.denominator),
        }
    }
}

/// As in print.
impl fmt::Debug for Fraction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl FromStr for Fraction {
    type Err = Error;
    /// Reads `a` or `a/b`.
    fn from_str(text: &str) -> Result<Fraction> {
        match text.split_once('/') {
            None => Ok(Fraction::from(text.parse::<Integer>()?)),
            Some((a, b)) => Fraction::new(a.parse::<Integer>()?, b.parse::<Integer>()?),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::integers;

    fn fractions(seed: u64, count: usize) -> Vec<Fraction> {
        let below = integers(seed + 100, count + 1).into_iter().filter(|x| !x.is_zero());
        integers(seed, count)
            .into_iter()
            .zip(below)
            .map(|(a, b)| Fraction::new(a, b).unwrap())
            .collect()
    }

    fn is_reduced(x: &Fraction) -> bool {
        !x.denominator.is_negative()
            && !x.denominator.is_zero()
            && x.numerator.gcd(&x.denominator).is_one()
    }

    #[test]
    fn laws_of_a_field() {
        for a in fractions(1, 40) {
            for (b, c) in fractions(2, 40).iter().zip(&fractions(3, 40)) {
                assert_eq!(&(&a + b) + c, &a + &(b + c));
                assert_eq!(&(&a * b) * c, &a * &(b * c));
                assert_eq!(&a * &(b + c), &(&a * b) + &(&a * c));
                assert_eq!(&(&a - b) + b, a);
                assert!(is_reduced(&(&a + b)) && is_reduced(&(&a * b)) && is_reduced(&(&a - b)));
                assert_eq!(a.divide(b).is_err(), b.is_zero());
                assert_eq!(a.cmp(b), (&a - b).numerator.cmp(&Integer::ZERO));
            }
            assert_eq!(a.to_string().parse(), Ok(a.clone()));
            assert!(Fraction::from(a.floor()) <= a && Fraction::from(a.floor() + 1) > a);
        }
    }

    #[test]
    fn dot_products() {
        let (a, b) = (fractions(4, 33), fractions(5, 33));
        let slow = a.iter().zip(&b).fold(Fraction::ZERO, |sum, (a, b)| &sum + &(a * b));
        assert_eq!(Fraction::dot(&a, &b), slow);
        assert_eq!(Fraction::dot(&a, &[]), Fraction::ZERO);
    }

    #[test]
    fn floating_point_numbers() {
        let numbers = [1.0, -0.1, 1e300, 1e-300, f64::MIN_POSITIVE, 5e-324, 1.5e-310, f64::MAX];
        for x in numbers {
            let exact = Fraction::from_f64(x).unwrap();
            assert_eq!(exact.to_f64(), x);
            // A little more or less than halfway to the next number decides how it is rounded.
            let next = Fraction::from_f64(x.next_up());
            let Ok(next) = next else { continue };
            let half = (&exact + &next).divide(&Fraction::from(2)).unwrap();
            let little = Fraction::new(1, &Integer::ONE << 2000).unwrap();
            assert_eq!((&half + &little).to_f64(), x.next_up(), "{x}");
            assert_eq!((&half - &little).to_f64(), x, "{x}");
        }
    }
}
