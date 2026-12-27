//! Many products modulo the same odd number.

use crate::Integer;
use crate::digits::{add_to, compare, inverse_of_odd, multiply, square, subtract_from};
use sorrel_base::{Error, Limits, Result};
use std::cmp::Ordering;

/// Arithmetic modulo an odd number n without any division (Montgomery, "Modular multiplication without
/// trial division", 1985). With R = 2^64 to the number of digits of n, every x stands for x / R.
#[derive(Clone, Debug)]
pub(crate) struct Montgomery {
    n: Vec<u64>,
    /// -1 / n modulo 2^128.
    inverse: u128,
    /// R^2 modulo n, which brings numbers into this form.
    square: Vec<u64>,
}

/// Memory for the products, so that they don't ask for new memory each time.
pub(crate) struct Scratch(Vec<u64>);

impl Montgomery {
    /// Prepares an odd modulus above 1.
    pub(crate) fn new(n: &Integer) -> Result<Montgomery> {
        if n.is_even() || n.is_negative() || n.is_one() {
            return Err(Error::invalid(format!("{n} is no odd modulus above 1")));
        }
        let digits = n.with_digits(|_, digits| digits.to_vec());
        let low = u128::from(digits[0]) | u128::from(digits.get(1).copied().unwrap_or(0)) << 64;
        let half = u128::from(inverse_of_odd(digits[0]));
        let inverse = half.wrapping_mul(2u128.wrapping_sub(low.wrapping_mul(half))).wrapping_neg();
        let power = &Integer::ONE << (128 * digits.len());
        let square = Montgomery::digits(&power.div_rem(n)?.1, digits.len());
        Ok(Montgomery { n: digits, inverse, square })
    }

    fn digits(x: &Integer, count: usize) -> Vec<u64> {
        x.with_digits(|_, digits| {
            let mut out = digits.to_vec();
            out.resize(count, 0);
            out
        })
    }

    pub(crate) fn scratch(&self) -> Scratch {
        Scratch(vec![0; 2 * self.n.len()])
    }

    /// `x` in Montgomery's form, for an `x` from 0 to n - 1.
    pub(crate) fn enter(&self, x: &Integer) -> Result<Vec<u64>> {
        let mut out = Montgomery::digits(x, self.n.len());
        let copy = out.clone();
        self.mul(&mut out, &copy, &self.square, &mut self.scratch())?;
        Ok(out)
    }

    /// The number that stands for `x`.
    pub(crate) fn leave(&self, x: &[u64]) -> Integer {
        let mut wide = x.to_vec();
        wide.resize(2 * x.len(), 0);
        let mut out = vec![0; x.len()];
        self.reduce(&mut out, &mut wide);
        Integer::from_digits(false, &out)
    }

    /// `out = a * b`.
    #[inline]
    pub(crate) fn mul(
        &self,
        out: &mut [u64],
        a: &[u64],
        b: &[u64],
        scratch: &mut Scratch,
    ) -> Result<()> {
        multiply(&mut scratch.0, a, b, &Limits::none())?;
        self.reduce(out, &mut scratch.0);
        Ok(())
    }

    /// `x = x * x`.
    #[inline]
    pub(crate) fn square(&self, x: &mut [u64], scratch: &mut Scratch) -> Result<()> {
        square(&mut scratch.0, x, &Limits::none())?;
        self.reduce(x, &mut scratch.0);
        Ok(())
    }

    /// `out = x / R` for an `x` below n * R. Adds multiples of n until the lower half of `x` is zero.
    fn reduce(&self, out: &mut [u64], x: &mut [u64]) {
        let size = self.n.len();
        let mut i = 0;
        while i + 1 < size {
            let low = u128::from(x[i]) | u128::from(x[i + 1]) << 64;
            let digits = low.wrapping_mul(self.inverse);
            // Two digits become zero, and there is room for the two that are carried.
            let carry = add_two_rows(&mut x[i..i + size], &self.n, digits);
            (x[i], x[i + 1]) = (carry as u64, (carry >> 64) as u64);
            i += 2;
        }
        if i < size {
            let digit = x[i].wrapping_mul(self.inverse as u64);
            x[i] = crate::digits::add_multiple(&mut x[i..i + size], &self.n, digit);
        }
        let (carries, high) = x.split_at_mut(size);
        let is_over = add_to(high, carries);
        if is_over || compare(high, &self.n) != Ordering::Less {
            subtract_from(high, &self.n);
        }
        out.copy_from_slice(high);
    }
}

/// `sum += a * digits` over the length of `a`. The two highest digits come back.
#[inline(always)]
fn add_two_rows(sum: &mut [u64], a: &[u64], digits: u128) -> u128 {
    let (low, high) = (digits as u64, (digits >> 64) as u64);
    let (mut one, mut two, mut before) = (0u64, 0u64, 0u64);
    for (sum, &a) in sum.iter_mut().zip(a) {
        let first;
        (first, one) = a.carrying_mul_add(low, *sum, one);
        (*sum, two) = before.carrying_mul_add(high, first, two);
        before = a;
    }
    let (below, top) = before.carrying_mul_add(high, one, two);
    u128::from(top) << 64 | u128::from(below)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::integers;

    #[test]
    fn products() {
        for n in integers(1, 60).iter().map(|n| (&n.abs() << 1) + 1).filter(|n| !n.is_one()) {
            let field = Montgomery::new(&n).unwrap();
            let mut scratch = field.scratch();
            for (a, b) in integers(2, 20).iter().zip(&integers(3, 20)) {
                let (a, b) = (a.div_rem(&n).unwrap().1, b.div_rem(&n).unwrap().1);
                let (mut x, y) = (field.enter(&a).unwrap(), field.enter(&b).unwrap());
                assert_eq!(field.leave(&x), a);
                let mut out = vec![0; x.len()];
                field.mul(&mut out, &x, &y, &mut scratch).unwrap();
                assert_eq!(field.leave(&out), (&a * &b).div_rem(&n).unwrap().1, "modulo {n}");
                field.square(&mut x, &mut scratch).unwrap();
                assert_eq!(field.leave(&x), (&a * &a).div_rem(&n).unwrap().1, "modulo {n}");
            }
        }
        assert!(Montgomery::new(&Integer::from(10)).is_err());
    }
}
