//! Division.

use super::arithmetic::unlimited;
use super::{Integer, Small, block};
use crate::digits::{divide, divide_by_digit, divide_exactly, shift_right, trim};
use sorrel_base::{Error, Limits, Result};
use sorrel_word::Modulus;
use std::cmp::Ordering;

impl Integer {
    /// The quotient, rounded down, and the remainder, which has the sign of the divisor. This is what `//`
    /// and `%` do in Python.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// let (q, r) = Integer::from(-7).div_rem(&Integer::from(2)).unwrap();
    /// assert_eq!((q, r), (Integer::from(-4), Integer::from(1)));
    /// assert!(q_is_an_error());
    /// fn q_is_an_error() -> bool {
    ///     Integer::from(7).div_rem(&Integer::ZERO).is_err()
    /// }
    /// ```
    pub fn div_rem(&self, divisor: &Integer) -> Result<(Integer, Integer)> {
        self.div_rem_within(divisor, &Limits::none())
    }

    /// The same as `div_rem`, but it stops when a limit is reached.
    pub fn div_rem_within(&self, divisor: &Integer, limits: &Limits) -> Result<(Integer, Integer)> {
        if let (Small(a), Small(b)) = (&self.0, &divisor.0)
            && let (Some(quotient), Some(rest)) = (a.checked_div(*b), a.checked_rem(*b))
        {
            let is_off = rest != 0 && (rest < 0) != (*b < 0);
            let rest = if is_off { rest + b } else { rest };
            return Ok((Integer(Small(quotient - i64::from(is_off))), Integer(Small(rest))));
        }
        let (mut quotient, mut rest) = self.truncated(divisor, limits)?;
        if !rest.is_zero() && rest.is_negative() != divisor.is_negative() {
            quotient -= 1;
            rest += divisor;
        }
        Ok((quotient, rest))
    }

    /// The quotient, rounded towards zero, and a remainder with the sign of this number.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// let (q, r) = Integer::from(-7).truncated(&Integer::from(2), &Limits::none()).unwrap();
    /// assert_eq!((q, r), (Integer::from(-3), Integer::from(-1)));
    /// ```
    pub fn truncated(&self, divisor: &Integer, limits: &Limits) -> Result<(Integer, Integer)> {
        if divisor.is_zero() {
            return Err(Error::DivisionByZero);
        }
        if self.compare_sizes(divisor) == Ordering::Less {
            return Ok((Integer::ZERO, self.clone()));
        }
        self.with_digits(|sign, a| {
            divisor.with_digits(|other, b| divide_digits((sign != other, sign), a, b, limits))
        })
    }

    /// The quotient if there is no remainder.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(-6).checked_quotient(&Integer::from(3)), Some(Integer::from(-2)));
    /// assert_eq!(Integer::from(7).checked_quotient(&Integer::from(3)), None);
    /// ```
    #[must_use]
    pub fn checked_quotient(&self, divisor: &Integer) -> Option<Integer> {
        let (quotient, rest) = self.truncated(divisor, &Limits::none()).ok()?;
        rest.is_zero().then_some(quotient)
    }

    /// The quotient by a divisor that is known to divide this number, which is faster than any other
    /// division. If it doesn't, the answer makes no sense. Dividing by zero gives zero.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// let a = Integer::from(10).power(50);
    /// assert_eq!(a.exact_quotient(&Integer::from(10).power(49)), Integer::from(10));
    /// ```
    #[must_use]
    pub fn exact_quotient(&self, divisor: &Integer) -> Integer {
        if let (Small(a), Small(b)) = (&self.0, &divisor.0) {
            return a.checked_div(*b).map_or_else(|| -self, Integer::from);
        }
        debug_assert!(self.checked_quotient(divisor).is_some());
        self.with_digits(|sign, a| {
            divisor.with_digits(|other_sign, b| match a.len() < b.len() || b.is_empty() {
                true => Integer::ZERO,
                false => divide_exact_digits(sign != other_sign, a, b),
            })
        })
    }
}

/// The quotient and the remainder of two sizes, with the signs that they shall have.
fn divide_digits(
    signs: (bool, bool),
    a: &[u64],
    b: &[u64],
    limits: &Limits,
) -> Result<(Integer, Integer)> {
    let count = a.len() + 1 - b.len();
    let _room = limits.room(8 * (a.len() + count))?;
    let mut quotient = block(count);
    if let &[digit] = b {
        let rest = divide_by_digit(&mut quotient[1..], a, &Modulus::new(digit)?);
        let rest = Integer::from_digits(signs.1, &[rest]);
        return Ok((Integer::from_block(signs.0, quotient, count), rest));
    }
    let mut rest = block(a.len() + 1);
    divide(&mut quotient[1..], &mut rest[1..], a, b, limits)?;
    Ok((Integer::from_block(signs.0, quotient, count), Integer::from_block(signs.1, rest, b.len())))
}

/// The quotient of two sizes when there is no remainder.
fn divide_exact_digits(sign: bool, a: &[u64], b: &[u64]) -> Integer {
    let count = a.len() + 1 - b.len();
    // Long ones are faster from the top, where whole products help.
    if count.min(b.len()) > 100 {
        return unlimited(divide_digits((sign, false), a, b, &Limits::none())).0;
    }
    // The method needs a divisor whose lowest digit is odd.
    let zeros = b.iter().take_while(|&&digit| digit == 0).count();
    let shift = b[zeros].trailing_zeros();
    let (mut rest, mut b) = (a[zeros..].to_vec(), b[zeros..].to_vec());
    shift_right(&mut rest, shift);
    shift_right(&mut b, shift);
    let mut quotient = block(count);
    let used = count.min(rest.len());
    divide_exactly(&mut quotient[1..=used], &mut rest, trim(&b));
    Integer::from_block(sign, quotient, count)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::integers;

    fn check(a: &Integer, b: &Integer) {
        let (quotient, rest) = a.div_rem(b).unwrap();
        assert_eq!(&(&quotient * b + &rest), a, "{a} / {b}");
        assert!(rest.compare_sizes(b).is_lt(), "{a} / {b}");
        assert!(rest.is_zero() || rest.is_negative() == b.is_negative(), "{a} / {b}");
        let (quotient, rest) = a.truncated(b, &Limits::none()).unwrap();
        assert_eq!(&(&quotient * b + &rest), a, "{a} / {b}");
        assert!(rest.is_zero() || rest.is_negative() == a.is_negative(), "{a} / {b}");
        assert_eq!((a * b).exact_quotient(b), *a, "({a} * {b}) / {b}");
        assert_eq!((a * b).checked_quotient(b).as_ref(), Some(a));
    }

    #[test]
    fn all_signs_and_sizes() {
        for a in integers(1, 80) {
            for b in integers(2, 80).iter().filter(|b| !b.is_zero()) {
                check(&a, b);
            }
            assert_eq!(a.div_rem(&Integer::ZERO), Err(Error::DivisionByZero));
        }
    }
}
