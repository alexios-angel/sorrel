//! Many products modulo the same odd number.

use crate::Integer;
use crate::digits::{
    add_multiple, add_one, add_to, compare, inverse_of_odd, multiply, square, subtract_from,
};
use sorrel_base::{Error, Limits, Result};
use std::cmp::Ordering;

/// From this many digits on, two products are faster than adding multiples of n row by row.
const LONG: usize = 600;

/// Arithmetic modulo an odd number n without any division (Montgomery, "Modular multiplication without
/// trial division", 1985). With R = 2^64 to the number of digits of n, every x stands for x / R.
#[derive(Clone, Debug)]
pub(crate) struct Montgomery<'a> {
    n: Vec<u64>,
    inverse: Inverse,
    /// R^2 modulo n, which brings numbers into this form.
    square: Vec<u64>,
    limits: &'a Limits,
}

/// -1 / n. It says how often n has to be added until the lower half of a product is zero.
#[derive(Clone, Debug)]
enum Inverse {
    /// Modulo 2^128, for two digits at a time.
    Short(u128),
    /// Modulo R, for all digits at once.
    Long(Vec<u64>),
}

/// Memory for the products, so that they don't ask for new memory each time.
pub(crate) struct Scratch {
    product: Vec<u64>,
    /// How often n is added, and that multiple of n. Only a long n needs these.
    factor: Vec<u64>,
    multiple: Vec<u64>,
}

impl<'a> Montgomery<'a> {
    /// Prepares an odd modulus above 1.
    pub(crate) fn new(n: &Integer, limits: &'a Limits) -> Result<Montgomery<'a>> {
        if n.is_even() || n.is_negative() || n.is_one() {
            return Err(Error::invalid(format!("{n} is no odd modulus above 1")));
        }
        let digits = n.with_digits(|_, digits| digits.to_vec());
        let inverse = match digits.len() < LONG {
            true => Inverse::Short(short_inverse(&digits)),
            false => Inverse::Long(long_inverse(&digits, limits)?),
        };
        let power = Integer::ONE.shift_left(128 * digits.len(), limits)?;
        let square = Montgomery::digits(&power.div_rem_within(n, limits)?.1, digits.len());
        Ok(Montgomery { n: digits, inverse, square, limits })
    }

    fn digits(x: &Integer, count: usize) -> Vec<u64> {
        x.with_digits(|_, digits| {
            let mut out = digits.to_vec();
            out.resize(count, 0);
            out
        })
    }

    pub(crate) fn scratch(&self) -> Scratch {
        let size = 2 * self.n.len();
        let more = if matches!(self.inverse, Inverse::Long(_)) { size } else { 0 };
        Scratch { product: vec![0; size], factor: vec![0; more], multiple: vec![0; more] }
    }

    /// `x` in Montgomery's form, for an `x` from 0 to n - 1.
    pub(crate) fn enter(&self, x: &Integer) -> Result<Vec<u64>> {
        let mut out = Montgomery::digits(x, self.n.len());
        let copy = out.clone();
        self.mul(&mut out, &copy, &self.square, &mut self.scratch())?;
        Ok(out)
    }

    /// The number that stands for `x`.
    pub(crate) fn leave(&self, x: &[u64]) -> Result<Integer> {
        let mut scratch = self.scratch();
        scratch.product[..x.len()].copy_from_slice(x);
        let mut out = vec![0; x.len()];
        self.reduce(&mut out, &mut scratch)?;
        Ok(Integer::from_digits(false, &out))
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
        multiply(&mut scratch.product, a, b, self.limits)?;
        self.reduce(out, scratch)
    }

    /// `x = x * x`.
    #[inline]
    pub(crate) fn square(&self, x: &mut [u64], scratch: &mut Scratch) -> Result<()> {
        square(&mut scratch.product, x, self.limits)?;
        self.reduce(x, scratch)
    }

    /// `out = x / R` for the x in `scratch.product`, which is below n * R. Adds multiples of n until the
    /// lower half of x is zero.
    fn reduce(&self, out: &mut [u64], scratch: &mut Scratch) -> Result<()> {
        let Scratch { product, factor, multiple } = scratch;
        let size = self.n.len();
        let is_over = match &self.inverse {
            &Inverse::Short(inverse) => self.add_rows(product, inverse),
            Inverse::Long(inverse) => {
                multiply(factor, &product[..size], inverse, self.limits)?;
                multiply(multiple, &factor[..size], &self.n, self.limits)?;
                // Both lower halves add up to R, unless they are zero.
                let carries = product[..size].iter().any(|&digit| digit != 0);
                let high = &mut product[size..];
                add_to(high, &multiple[size..]) | (carries && add_one(high))
            }
        };
        let high = &mut product[size..];
        if is_over || compare(high, &self.n) != Ordering::Less {
            subtract_from(high, &self.n);
        }
        out.copy_from_slice(high);
        Ok(())
    }

    /// Makes the lower half of `x` zero, two digits at a time. Says whether the upper half is too long now.
    fn add_rows(&self, x: &mut [u64], inverse: u128) -> bool {
        let size = self.n.len();
        let mut i = 0;
        while i + 1 < size {
            let low = u128::from(x[i]) | u128::from(x[i + 1]) << 64;
            let digits = low.wrapping_mul(inverse);
            // Two digits become zero, and there is room for the two that are carried.
            let carry = add_two_rows(&mut x[i..i + size], &self.n, digits);
            (x[i], x[i + 1]) = (carry as u64, (carry >> 64) as u64);
            i += 2;
        }
        if i < size {
            let digit = x[i].wrapping_mul(inverse as u64);
            x[i] = add_multiple(&mut x[i..i + size], &self.n, digit);
        }
        let (carries, high) = x.split_at_mut(size);
        add_to(high, carries)
    }
}

fn short_inverse(n: &[u64]) -> u128 {
    let low = u128::from(n[0]) | u128::from(n.get(1).copied().unwrap_or(0)) << 64;
    let half = u128::from(inverse_of_odd(n[0]));
    half.wrapping_mul(2u128.wrapping_sub(low.wrapping_mul(half))).wrapping_neg()
}

/// By Newton's method: if n * x + 1 = e is zero in its lowest digits, then n * (x + x * e) + 1 = e^2 is
/// zero in twice as many.
fn long_inverse(n: &[u64], limits: &Limits) -> Result<Vec<u64>> {
    let mut inverse = vec![inverse_of_odd(n[0]).wrapping_neg()];
    while inverse.len() < n.len() {
        let known = inverse.len();
        let size = (2 * known).min(n.len());
        let mut error = vec![0; size + known];
        multiply(&mut error, &n[..size], &inverse, limits)?;
        add_one(&mut error[..size]);
        let mut next = vec![0; size];
        multiply(&mut next, &error[known..size], &inverse, limits)?;
        inverse.extend_from_slice(&next[..size - known]);
    }
    Ok(inverse)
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
    use sorrel_base::Random;

    fn check(field: &Montgomery, n: &Integer, a: &Integer, b: &Integer) {
        let (a, b) = (a.div_rem(n).unwrap().1, b.div_rem(n).unwrap().1);
        let (mut x, y) = (field.enter(&a).unwrap(), field.enter(&b).unwrap());
        assert_eq!(field.leave(&x), Ok(a.clone()));
        let (mut out, mut scratch) = (vec![0; x.len()], field.scratch());
        field.mul(&mut out, &x, &y, &mut scratch).unwrap();
        assert_eq!(field.leave(&out), Ok((&a * &b).div_rem(n).unwrap().1), "modulo {n}");
        field.square(&mut x, &mut scratch).unwrap();
        assert_eq!(field.leave(&x), Ok((&a * &a).div_rem(n).unwrap().1), "modulo {n}");
    }

    #[test]
    fn products() {
        let (none, mut random) = (Limits::none(), Random::new(4));
        let long = [LONG - 1, LONG, LONG + 1, 2 * LONG + 3].map(|n| random.digits(n, 0));
        let long = long.iter().map(|digits| Integer::from_digits(false, digits));
        let moduli = integers(1, 60).into_iter().chain(long).map(|n| (&n.abs() << 1) + 1);
        for n in moduli.filter(|n| !n.is_one()) {
            let field = Montgomery::new(&n, &none).unwrap();
            let edges = [Integer::ZERO, Integer::ONE, &n - 1];
            for (a, b) in integers(2, 20).iter().chain(&edges).zip(&integers(3, 23)) {
                check(&field, &n, a, b);
            }
        }
        assert!(Montgomery::new(&Integer::from(10), &none).is_err());
    }
}
