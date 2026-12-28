//! Sums, products and shifts.

use super::{Integer, Large, Small};
use crate::digits::{
    add, add_multiple, add_to, compare, multiply, shift_left, square, subtract, subtract_from, trim,
};
use sorrel_base::{Error, Limits, Result, Room, Stop, unlimited};
use std::cmp::Ordering;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Shl, Shr, Sub, SubAssign};

/// A product of up to this many digits is made in a register's neighbourhood, without a block.
const SHORT: usize = 16;

/// Asks for the memory of a number with this many digits. An index has to be able to count its bits, or
/// `bits` would be wrong. With 64 bits, no memory holds a number that is too long for that.
fn room(digits: usize, limits: &Limits) -> Result<Room> {
    if usize::BITS < 64 && digits > usize::MAX / 128 {
        return Err(Error::Stopped(Stop::Memory));
    }
    limits.room(8 * digits)
}

impl Integer {
    /// Makes this number `a + b`, in its old memory if that is large enough.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// let mut sum = Integer::ZERO;
    /// sum.assign_sum(&Integer::from(2), &Integer::from(3));
    /// assert_eq!(sum, Integer::from(5));
    /// ```
    #[inline]
    pub fn assign_sum(&mut self, a: &Integer, b: &Integer) {
        if let (Small(a), Small(b)) = (&a.0, &b.0)
            && let Some(sum) = a.checked_add(*b)
        {
            self.0 = Small(sum);
            return;
        }
        self.assign_sum_of_parts(a, b, false);
    }

    /// Makes this number `a - b`, in its old memory if that is large enough.
    #[inline]
    pub fn assign_difference(&mut self, a: &Integer, b: &Integer) {
        if let (Small(a), Small(b)) = (&a.0, &b.0)
            && let Some(difference) = a.checked_sub(*b)
        {
            self.0 = Small(difference);
            return;
        }
        self.assign_sum_of_parts(a, b, true);
    }

    /// Makes this number `a * b`, in its old memory if that is large enough.
    #[inline]
    pub fn assign_product(&mut self, a: &Integer, b: &Integer) {
        if let (Small(a), Small(b)) = (&a.0, &b.0) {
            self.assign_wide(i128::from(*a) * i128::from(*b));
        } else {
            unlimited(self.assign_large_product(a, b, &Limits::none()));
        }
    }

    #[inline]
    fn assign_wide(&mut self, wide: i128) {
        if let Ok(small) = i64::try_from(wide) {
            self.0 = Small(small);
            return;
        }
        let size = wide.unsigned_abs();
        let mut words = self.take_block(2);
        (words[1], words[2]) = (size as u64, (size >> 64) as u64);
        *self = Integer::from_block(wide < 0, words, 2);
    }

    #[inline(never)]
    fn assign_sum_of_parts(&mut self, a: &Integer, b: &Integer, is_difference: bool) {
        let (mut x, mut y) = (0, 0);
        let ((s, a), (t, b)) = (a.view(&mut x), b.view(&mut y));
        let t = t != is_difference;
        let is_less = compare(a, b) == Ordering::Less;
        let (sign, a, b) = if is_less { (t, b, a) } else { (s, a, b) };
        let digits = a.len() + 1;
        let mut words = self.take_block(digits);
        let (out, top) = words[1..=digits].split_at_mut(a.len());
        top[0] = if s == t { u64::from(add(out, a, b)) } else { u64::from(subtract(out, a, b)) };
        *self = Integer::from_block(sign, words, digits);
    }

    #[inline(never)]
    fn assign_large_product(&mut self, a: &Integer, b: &Integer, limits: &Limits) -> Result<()> {
        let is_square = std::ptr::eq(a, b);
        let (mut x, mut y) = (0, 0);
        let ((s, a), (t, b)) = (a.view(&mut x), b.view(&mut y));
        let digits = a.len() + b.len();
        let _room = room(digits, limits)?;
        let mut words = self.take_block(digits);
        if is_square {
            square(&mut words[1..=digits], a, limits)?;
        } else {
            multiply(&mut words[1..=digits], a, b, limits)?;
        }
        *self = Integer::from_block(s != t, words, digits);
        Ok(())
    }

    /// The product, or an error if a limit was reached.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// let seven = Integer::from(7);
    /// assert_eq!(seven.multiply(&seven, &Limits::none()), Ok(Integer::from(49)));
    /// ```
    pub fn multiply(&self, other: &Integer, limits: &Limits) -> Result<Integer> {
        let mut product = Integer::ZERO;
        if let (Small(a), Small(b)) = (&self.0, &other.0) {
            product.assign_wide(i128::from(*a) * i128::from(*b));
        } else {
            product.assign_large_product(self, other, limits)?;
        }
        Ok(product)
    }

    /// Adds `a * b`.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// let mut sum = Integer::from(1);
    /// sum.add_product(&Integer::from(2), &Integer::from(3));
    /// assert_eq!(sum, Integer::from(7));
    /// ```
    #[inline]
    pub fn add_product(&mut self, a: &Integer, b: &Integer) {
        if let (Small(sum), Small(a), Small(b)) = (&self.0, &a.0, &b.0) {
            self.assign_wide(i128::from(*a) * i128::from(*b) + i128::from(*sum));
        } else {
            self.add_large_product(a, b, false);
        }
    }

    /// Subtracts `a * b`.
    #[inline]
    pub fn subtract_product(&mut self, a: &Integer, b: &Integer) {
        if let (Small(sum), Small(a), Small(b)) = (&self.0, &a.0, &b.0) {
            self.assign_wide(i128::from(*sum) - i128::from(*a) * i128::from(*b));
        } else {
            self.add_large_product(a, b, true);
        }
    }

    #[inline(never)]
    fn add_large_product(&mut self, a: &Integer, b: &Integer, is_difference: bool) {
        let (mut x, mut y) = (0, 0);
        let ((s, a), (t, b)) = (a.view(&mut x), b.view(&mut y));
        let digits = a.len() + b.len();
        let sign = (s != t) != is_difference;
        if digits <= SHORT {
            let mut product = [0; SHORT];
            unlimited(multiply(&mut product[..digits], a, b, &Limits::none()));
            self.accumulate(sign, trim(&product[..digits]));
        } else {
            let mut product = vec![0; digits];
            unlimited(multiply(&mut product, a, b, &Limits::none()));
            self.accumulate(sign, trim(&product));
        }
    }

    /// Adds a number given by its sign and its digits, without zeros at the top.
    fn accumulate(&mut self, sign: bool, b: &[u64]) {
        if !self.accumulate_in_place(sign, b) {
            let old = std::mem::take(self);
            self.assign_sum_of_parts(&old, &Integer::from_digits(sign, b), false);
        }
    }

    /// Does the same if the old block is large enough and the sign stays.
    fn accumulate_in_place(&mut self, sign: bool, b: &[u64]) -> bool {
        let Large(words) = &mut self.0 else { return false };
        let used = (words[0] >> 1) as usize;
        let own_sign = words[0] & 1 == 1;
        if sign == own_sign && words.len() > used.max(b.len()) + 1 {
            let digits = used.max(b.len()) + 1;
            words[used + 1..=digits].fill(0);
            add_to(&mut words[1..=digits], b);
            words[0] = (trim(&words[1..=digits]).len() as u64) << 1 | u64::from(sign);
            return true;
        }
        if sign != own_sign && compare(&words[1..=used], b) == Ordering::Greater {
            subtract_from(&mut words[1..=used], b);
            let words = self.take_block(used);
            *self = Integer::from_block(own_sign, words, used);
            return true;
        }
        false
    }

    /// The sum of all `a[i] * b[i]`.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// let list = [1, 2, 3].map(Integer::from);
    /// assert_eq!(Integer::dot(&list, &list), Integer::from(14));
    /// ```
    #[must_use]
    pub fn dot(a: &[Integer], b: &[Integer]) -> Integer {
        // Small products are added up in three words, and large ones in a sum for each sign.
        let (mut low, mut high) = (0u128, 0i64);
        let mut large = [Vec::new(), Vec::new()];
        for (a, b) in a.iter().zip(b) {
            if let (Small(a), Small(b)) = (&a.0, &b.0) {
                let product = i128::from(*a) * i128::from(*b);
                let carry;
                (low, carry) = low.overflowing_add(product as u128);
                high += (product >> 127) as i64 + i64::from(carry);
            } else {
                add_to_sums(&mut large, a, b);
            }
        }
        let is_negative = high < 0;
        if is_negative {
            (low, high) = (low.wrapping_neg(), !high + i64::from(low == 0));
        }
        let small = [low as u64, (low >> 64) as u64, high as u64];
        let mut sum = Integer::from_digits(is_negative, &small);
        sum += Integer::from_digits(false, &large[0]);
        sum += Integer::from_digits(true, &large[1]);
        sum
    }

    /// The number times a power of two, or an error if there is no memory for it.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(3).shift_left(4, &Limits::none()), Ok(Integer::from(48)));
    /// assert!(Integer::from(3).shift_left(usize::MAX, &Limits::none()).is_err());
    /// ```
    pub fn shift_left(&self, places: usize, limits: &Limits) -> Result<Integer> {
        let (places, shift) = (places / 64, (places % 64) as u32);
        self.with_digits(|is_negative, digits| {
            if digits.is_empty() {
                return Ok(Integer::ZERO);
            }
            let count = digits.len() + places + 1;
            let _room = room(count, limits)?;
            let mut words: Vec<u64> = Vec::new();
            words.try_reserve_exact(count + 1).map_err(|_| Error::Stopped(Stop::Memory))?;
            words.resize(count + 1, 0);
            words[count] = shift_left(&mut words[places + 1..], digits, shift);
            Ok(Integer::from_block(is_negative, words.into(), count))
        })
    }
}

/// Adds a product to the sum of those with the same sign.
#[inline(never)]
fn add_to_sums(sums: &mut [Vec<u64>; 2], a: &Integer, b: &Integer) {
    let (mut x, mut y) = (0, 0);
    let ((s, a), (t, b)) = (a.view(&mut x), b.view(&mut y));
    let sum = &mut sums[usize::from(s != t)];
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    // One digit more is enough for the carries of 2^64 products.
    if sum.len() < a.len() + b.len() + 1 {
        sum.resize(a.len() + b.len() + 1, 0);
    }
    if b.len() > SHORT {
        let mut product = vec![0; a.len() + b.len()];
        unlimited(multiply(&mut product, a, b, &Limits::none()));
        add_to(sum, &product);
        return;
    }
    for (i, &digit) in b.iter().enumerate() {
        let carry = add_multiple(&mut sum[i..], a, digit);
        add_to(&mut sum[i + a.len()..], &[carry]);
    }
}

/// Implements an operator for numbers, references and `i64` by a method for references.
macro_rules! operator {
    ($trait:ident, $name:ident, $assign_trait:ident, $assign:ident, $method:ident) => {
        impl $trait<&Integer> for &Integer {
            type Output = Integer;
            #[inline]
            fn $name(self, other: &Integer) -> Integer {
                let mut result = Integer::ZERO;
                result.$method(self, other);
                result
            }
        }
        impl $trait<Integer> for Integer {
            type Output = Integer;
            #[inline]
            fn $name(self, other: Integer) -> Integer {
                (&self).$name(&other)
            }
        }
        impl $trait<&Integer> for Integer {
            type Output = Integer;
            #[inline]
            fn $name(self, other: &Integer) -> Integer {
                (&self).$name(other)
            }
        }
        impl $trait<Integer> for &Integer {
            type Output = Integer;
            #[inline]
            fn $name(self, other: Integer) -> Integer {
                self.$name(&other)
            }
        }
        impl $trait<i64> for &Integer {
            type Output = Integer;
            #[inline]
            fn $name(self, other: i64) -> Integer {
                self.$name(&Integer::from(other))
            }
        }
        impl $trait<i64> for Integer {
            type Output = Integer;
            #[inline]
            fn $name(self, other: i64) -> Integer {
                (&self).$name(&Integer::from(other))
            }
        }
        impl $assign_trait<Integer> for Integer {
            #[inline]
            fn $assign(&mut self, other: Integer) {
                self.$assign(&other);
            }
        }
        impl $assign_trait<i64> for Integer {
            #[inline]
            fn $assign(&mut self, other: i64) {
                self.$assign(&Integer::from(other));
            }
        }
    };
}

operator!(Add, add, AddAssign, add_assign, assign_sum);
operator!(Sub, sub, SubAssign, sub_assign, assign_difference);
operator!(Mul, mul, MulAssign, mul_assign, assign_product);

impl AddAssign<&Integer> for Integer {
    #[inline]
    fn add_assign(&mut self, other: &Integer) {
        if let (Small(a), Small(b)) = (&self.0, &other.0) {
            self.assign_wide(i128::from(*a) + i128::from(*b));
        } else {
            other.with_digits(|sign, digits| self.accumulate(sign, digits));
        }
    }
}

impl SubAssign<&Integer> for Integer {
    #[inline]
    fn sub_assign(&mut self, other: &Integer) {
        if let (Small(a), Small(b)) = (&self.0, &other.0) {
            self.assign_wide(i128::from(*a) - i128::from(*b));
        } else {
            other.with_digits(|sign, digits| self.accumulate(!sign, digits));
        }
    }
}

impl MulAssign<&Integer> for Integer {
    #[inline]
    fn mul_assign(&mut self, other: &Integer) {
        *self = &*self * other;
    }
}

impl Neg for Integer {
    type Output = Integer;
    #[inline]
    fn neg(mut self) -> Integer {
        match &mut self.0 {
            Small(small) if *small != i64::MIN => Integer(Small(-*small)),
            // 2^63 is the smallest large number, and its negative is a small one.
            Large(words) if words[..2] != [2, 1 << 63] => {
                words[0] ^= 1;
                self
            }
            _ => self.with_digits(|is_negative, digits| Integer::from_digits(!is_negative, digits)),
        }
    }
}

impl Neg for &Integer {
    type Output = Integer;
    #[inline]
    fn neg(self) -> Integer {
        -self.clone()
    }
}

impl Shl<usize> for &Integer {
    type Output = Integer;
    fn shl(self, places: usize) -> Integer {
        unlimited(self.shift_left(places, &Limits::none()))
    }
}

impl Shr<usize> for &Integer {
    type Output = Integer;
    /// Rounds down, for negative numbers too.
    fn shr(self, places: usize) -> Integer {
        let (skip, shift) = (places / 64, (places % 64) as u32);
        self.with_digits(|is_negative, digits| {
            let high = digits.get(skip..).unwrap_or(&[]);
            let mut result = high.to_vec();
            crate::digits::shift_right(&mut result, shift);
            let size = Integer::from_digits(false, &result);
            if !is_negative {
                return size;
            }
            let lost = digits.iter().take(skip).any(|&digit| digit != 0)
                || high.first().is_some_and(|digit| digit & ((1 << shift) - 1) != 0);
            -(size + i64::from(lost))
        })
    }
}

impl std::iter::Sum for Integer {
    fn sum<I: Iterator<Item = Integer>>(numbers: I) -> Integer {
        numbers.fold(Integer::ZERO, |sum, x| sum + x)
    }
}

impl std::iter::Product for Integer {
    fn product<I: Iterator<Item = Integer>>(numbers: I) -> Integer {
        numbers.fold(Integer::ONE, |product, x| product * x)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::integers;

    #[test]
    fn laws() {
        let numbers = integers(1, 60);
        for a in &numbers {
            for b in &numbers {
                let c = &numbers[(a.bits() * 7 + b.bits()) % numbers.len()];
                assert_eq!(a + b, b + a);
                assert_eq!(&(a + b) - b, *a);
                assert_eq!(a - b, -(b - a));
                assert_eq!(a * b, b * a);
                assert_eq!((a + b) * c, a * c + b * c);
                assert_eq!((a * b) * c, a * &(b * c));
                let mut sum = c.clone();
                sum.add_product(a, b);
                assert_eq!(sum, c + a * b);
                sum.subtract_product(a, b);
                assert_eq!(&sum, c);
            }
            assert_eq!(a * a, a * &a.clone());
        }
    }

    #[test]
    fn dot_products() {
        let (a, b) = (integers(2, 50), integers(3, 50));
        for length in [0, 1, 2, 7, 50] {
            let slow: Integer = a.iter().zip(&b).take(length).map(|(a, b)| a * b).sum();
            assert_eq!(Integer::dot(&a[..length], &b[..length]), slow);
        }
        let lowest = vec![Integer::from(i64::MIN); 9];
        assert_eq!(Integer::dot(&lowest, &lowest), &Integer::from(9) << 126);
    }

    #[test]
    fn shifts() {
        for a in integers(4, 40) {
            for places in [0, 1, 63, 64, 65, 200] {
                let power = Integer::from(2).power(places as u64);
                assert_eq!(&a << places, &a * &power);
                let (quotient, _) = a.div_rem(&power).unwrap();
                assert_eq!(&a >> places, quotient, "{a} >> {places}");
            }
        }
    }

    #[test]
    fn the_border_between_small_and_large() {
        let top = Integer::from(i64::MAX) + 1;
        assert_eq!(-&top, Integer::from(i64::MIN));
        assert_eq!(-Integer::from(i64::MIN), top);
        assert_eq!(&top - 1, Integer::from(i64::MAX));
        assert_eq!(&(&top + &top) - &top, top);
        assert_eq!(Integer::from(i64::MIN) * -1, top);
    }
}
