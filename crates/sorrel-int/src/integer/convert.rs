//! From numbers of the processor, and back.

use super::{Integer, Small};
use crate::digits;
use sorrel_base::{Error, Result};
use sorrel_word::{Digits, Modulus};

macro_rules! from_small {
    ($($type:ty),*) => {$(
        impl From<$type> for Integer {
            #[inline]
            fn from(x: $type) -> Integer {
                Integer(Small(i64::from(x)))
            }
        }
    )*};
}

from_small!(i64, i32, u32, bool);

impl From<u64> for Integer {
    #[inline]
    fn from(x: u64) -> Integer {
        i64::try_from(x).map_or_else(|_| Integer::from_digits(false, &[x]), Integer::from)
    }
}

impl From<usize> for Integer {
    fn from(x: usize) -> Integer {
        Integer::from(x as u64)
    }
}

impl From<u128> for Integer {
    fn from(x: u128) -> Integer {
        Integer::from_digits(false, &[x as u64, (x >> 64) as u64])
    }
}

impl From<i128> for Integer {
    fn from(x: i128) -> Integer {
        let size = x.unsigned_abs();
        Integer::from_digits(x < 0, &[size as u64, (size >> 64) as u64])
    }
}

/// So that lists of integers can be multiplied like polynomials.
impl Digits for Integer {
    #[inline]
    fn with_digits<T>(&self, use_them: impl FnOnce(bool, &[u64]) -> T) -> T {
        self.with_digits(use_them)
    }
}

impl Integer {
    /// The number, if it fits.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(-5).to_i64(), Some(-5));
    /// assert_eq!(Integer::from(u64::MAX).to_i64(), None);
    /// ```
    #[must_use]
    #[inline]
    pub fn to_i64(&self) -> Option<i64> {
        if let Small(small) = self.0 { Some(small) } else { None }
    }

    /// The number, if it fits.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(u64::MAX).to_u64(), Some(u64::MAX));
    /// assert_eq!(Integer::from(-5).to_u64(), None);
    /// ```
    #[must_use]
    #[inline]
    pub fn to_u64(&self) -> Option<u64> {
        self.with_digits(|is_negative, digits| match digits {
            [] => Some(0),
            &[digit] if !is_negative => Some(digit),
            _ => None,
        })
    }

    /// The number, if it fits into a `usize`.
    #[must_use]
    pub fn to_usize(&self) -> Option<usize> {
        self.to_u64().and_then(|x| usize::try_from(x).ok())
    }

    /// The nearest floating-point number, or an infinite one. Between two that are equally near, it is the
    /// one whose last bit is zero.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from((1i64 << 53) + 1).to_f64(), 9007199254740992.0);
    /// ```
    #[must_use]
    pub fn to_f64(&self) -> f64 {
        let (size, exponent) = self.to_f64_parts();
        // The power is exact, and so is the product, unless it is too large.
        let size =
            if exponent > 1000 { f64::INFINITY } else { size * f64::powi(2.0, exponent as i32) };
        if self.is_negative() { -size } else { size }
    }

    /// A floating-point number m with |self| = m * 2^e, nearly, and e. It is rounded to the nearest one.
    #[must_use]
    pub fn to_f64_parts(&self) -> (f64, usize) {
        self.with_digits(|_, digits| {
            let extra = digits::bits(digits).saturating_sub(64);
            let mut high = digits.get(extra / 64..).unwrap_or(&[]).to_vec();
            digits::shift_right(&mut high, (extra % 64) as u32);
            let low_zeros = digits.iter().take_while(|&&digit| digit == 0).count();
            let is_exact =
                extra == 0 || 64 * low_zeros + digits[low_zeros].trailing_zeros() as usize >= extra;
            let top = high.first().copied().unwrap_or(0);
            // The lowest of the 64 bits only matters for rounding, so it can stand for all below it.
            ((top | u64::from(!is_exact)) as f64, extra)
        })
    }

    /// The whole number that a floating-point number is, or an error if it is none.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from_f64(-1e3), Ok(Integer::from(-1000)));
    /// assert!(Integer::from_f64(0.5).is_err() && Integer::from_f64(f64::NAN).is_err());
    /// ```
    pub fn from_f64(x: f64) -> Result<Integer> {
        if !x.is_finite() || x.fract() != 0.0 {
            return Err(Error::invalid(format!("{x} is no whole number")));
        }
        let exponent = ((x.to_bits() >> 52) & 0x7ff) as usize;
        if x.abs() < 9e15 {
            return Ok(Integer::from(x as i64));
        }
        let mantissa = x.to_bits() & ((1 << 52) - 1) | 1 << 52;
        let size = &Integer::from(mantissa) << (exponent - 1075);
        Ok(if x < 0.0 { -size } else { size })
    }

    /// The remainder in [0, n) for a modulus of one word.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// use sorrel_word::Modulus;
    /// assert_eq!(Integer::from(-1).modulo_word(&Modulus::new(7).unwrap()), 6);
    /// ```
    #[must_use]
    #[inline]
    pub fn modulo_word(&self, n: &Modulus) -> u64 {
        self.with_digits(|is_negative, digits| {
            let size = match digits {
                [] => 0,
                &[digit] => n.reduce(digit),
                _ => digits::remainder_by_digit(digits, n),
            };
            if is_negative { n.negate(size) } else { size }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::integers;

    #[test]
    fn words() {
        for x in [0, 1, -1, i64::MAX, i64::MIN] {
            assert_eq!(Integer::from(x).to_i64(), Some(x));
            assert_eq!(Integer::from(i128::from(x)), Integer::from(x));
        }
        assert_eq!(Integer::from(u128::MAX), (&Integer::ONE << 128) - 1);
        assert_eq!(Integer::from(i128::MIN), -(&Integer::ONE << 127));
        assert_eq!(Integer::from(1u64 << 63).to_i64(), None);
    }

    #[test]
    fn floating_point_numbers() {
        for x in integers(1, 100) {
            // Above 2^1024 there are none.
            let x = &x >> x.bits().saturating_sub(1023);
            let near = x.to_f64();
            let back = Integer::from_f64(near).unwrap();
            // Half a unit in the last of 53 places.
            assert!((&back - &x).bits() + 53 <= x.bits().max(53), "{x}");
            assert_eq!(back.to_f64(), near);
        }
        // Halves go to the even neighbour, and one bit far below decides otherwise.
        let half = (&Integer::from((1i64 << 53) + 1) << 100).to_f64();
        assert_eq!(half, f64::powi(2.0, 153));
        let more = ((&Integer::from((1i64 << 53) + 1) << 100) + 1).to_f64();
        assert_eq!(more, f64::powi(2.0, 153) + f64::powi(2.0, 101));
        assert_eq!((&Integer::ONE << 1024).to_f64(), f64::INFINITY);
        assert_eq!((-(&Integer::ONE << 70_000)).to_f64(), f64::NEG_INFINITY);
        assert_eq!((&Integer::ONE << 1023).to_f64(), f64::powi(2.0, 1023));
    }

    #[test]
    fn remainders() {
        for x in integers(2, 60) {
            for n in [1, 2, 10, u64::MAX] {
                let slow = x.div_rem(&Integer::from(n)).unwrap().1;
                assert_eq!(Integer::from(x.modulo_word(&Modulus::new(n).unwrap())), slow);
            }
        }
    }
}
