//! Division with remainder: digit by digit for short quotients, and by halves for long ones.
//!
//! The recursion is `RecursiveDivRem` in Brent and Zimmermann, "Modern Computer Arithmetic", 2010. The
//! remainder stays in the place of the dividend all the time, so a guess that is too
//! large shows as a borrow at the top.

use super::{
    add_to, compare, multiply, shift_left, shift_right, subtract_from, subtract_multiple,
    subtract_one, trim,
};
use sorrel_base::{Limits, Result};
use sorrel_word::Modulus;
use std::cmp::Ordering;

/// Quotients and divisors with fewer digits are done digit by digit.
const RECURSION: usize = 48;

/// Divides by one digit. `quotient` is as long as `a`, and the remainder comes back.
pub(crate) fn divide_by_digit(quotient: &mut [u64], a: &[u64], divisor: &Modulus) -> u64 {
    let mut rest = 0;
    for (quotient, &a) in quotient.iter_mut().zip(a).rev() {
        (*quotient, rest) = divisor.div_rem_wide(rest, a);
    }
    rest
}

/// The remainder of a division by one digit.
pub(crate) fn remainder_by_digit(a: &[u64], divisor: &Modulus) -> u64 {
    a.iter().rev().fold(0, |rest, &a| divisor.div_rem_wide(rest, a).1)
}

/// The two highest digits of a divisor whose highest bit is set, and floor((B^3 - 1) / them) - B for
/// B = 2^64.
///
/// The method is Möller and Granlund, "Improved division by invariant integers", IEEE Transactions on
/// Computers 60 (2011), algorithms 4 and 6.
#[derive(Clone, Copy, Debug)]
struct TopTwo {
    value: u128,
    reciprocal: u64,
}

impl TopTwo {
    fn new(high: u64, low: u64) -> TopTwo {
        let mut reciprocal = (u128::MAX / u128::from(high)) as u64;
        let mut p = high.wrapping_mul(reciprocal).wrapping_add(low);
        if p < low {
            reciprocal = reciprocal.wrapping_sub(1);
            if p >= high {
                reciprocal = reciprocal.wrapping_sub(1);
                p -= high;
            }
            p = p.wrapping_sub(high);
        }
        let value = u128::from(high) << 64 | u128::from(low);
        let product = u128::from(reciprocal) * u128::from(low);
        let (sum, is_over) = p.overflowing_add((product >> 64) as u64);
        if is_over {
            reciprocal = reciprocal.wrapping_sub(1);
            if u128::from(sum) << 64 | u128::from(product as u64) >= value {
                reciprocal = reciprocal.wrapping_sub(1);
            }
        }
        TopTwo { value, reciprocal }
    }

    /// Divides three digits, of which the higher two are below the divisor.
    #[inline(always)]
    fn divide(&self, high: u128, low: u64) -> (u64, u128) {
        let (d1, d0) = ((self.value >> 64) as u64, self.value as u64);
        let guess = u128::from(self.reciprocal) * (high >> 64) + high;
        let (mut quotient, below) = ((guess >> 64) as u64, guess as u64);
        let top = (high as u64).wrapping_sub(quotient.wrapping_mul(d1));
        let mut rest = (u128::from(top) << 64 | u128::from(low))
            .wrapping_sub(self.value)
            .wrapping_sub(u128::from(quotient) * u128::from(d0));
        quotient = quotient.wrapping_add(1);
        if (rest >> 64) as u64 >= below {
            quotient = quotient.wrapping_sub(1);
            rest = rest.wrapping_add(self.value);
        }
        if rest >= self.value {
            quotient = quotient.wrapping_add(1);
            rest -= self.value;
        }
        (quotient, rest)
    }
}

/// A divisor of two digits or more, moved up until its highest bit is set.
#[derive(Clone, Debug)]
pub(crate) struct Divisor {
    digits: Vec<u64>,
    shift: u32,
    top: TopTwo,
}

impl Divisor {
    /// Prepares a divisor without zeros at the top.
    pub(crate) fn new(divisor: &[u64]) -> Divisor {
        let shift = divisor[divisor.len() - 1].leading_zeros();
        let mut digits = vec![0; divisor.len()];
        shift_left(&mut digits, divisor, shift);
        let top = TopTwo::new(digits[digits.len() - 1], digits[digits.len() - 2]);
        Divisor { digits, shift, top }
    }

    /// How many digits it has.
    pub(crate) fn len(&self) -> usize {
        self.digits.len()
    }

    /// Divides `a`. `rest` needs one digit more than `a`, and has the remainder in its lowest digits
    /// afterwards. `quotient` has as many digits as `rest` has more than the divisor.
    pub(crate) fn divide(
        &self,
        quotient: &mut [u64],
        rest: &mut [u64],
        a: &[u64],
        limits: &Limits,
    ) -> Result<()> {
        // The new top digit is below the highest digit of the divisor, so the quotient has room.
        let top = shift_left(rest, a, self.shift);
        rest[a.len()] = top;
        self.divide_blocks(quotient, rest, limits)?;
        shift_right(&mut rest[..self.digits.len()], self.shift);
        Ok(())
    }

    /// Cuts a long quotient into pieces as long as the divisor.
    fn divide_blocks(&self, quotient: &mut [u64], rest: &mut [u64], limits: &Limits) -> Result<()> {
        let size = self.digits.len();
        let mut left = quotient.len();
        while left > 0 {
            let next = (left - 1) / size * size;
            let part = &mut rest[next..left + size];
            divide_normal(&mut quotient[next..left], part, &self.digits, self.top, limits)?;
            left = next;
            limits.check()?;
        }
        Ok(())
    }
}

/// Divides `a` by a divisor of at least two digits, both without zeros at the top. See
/// [`Divisor::divide`] for the lengths.
pub(crate) fn divide(
    quotient: &mut [u64],
    rest: &mut [u64],
    a: &[u64],
    divisor: &[u64],
    limits: &Limits,
) -> Result<()> {
    Divisor::new(divisor).divide(quotient, rest, a, limits)
}

/// Divides `rest` by a divisor with its highest bit set. The quotient must fit into `quotient`, whose
/// length and that of the divisor make up the length of `rest`.
fn divide_normal(
    quotient: &mut [u64],
    rest: &mut [u64],
    divisor: &[u64],
    top: TopTwo,
    limits: &Limits,
) -> Result<()> {
    let half = quotient.len() / 2;
    if quotient.len() < RECURSION || divisor.len() < half + 2 {
        divide_by_digits(quotient, rest, divisor, top);
        return Ok(());
    }
    let (low, high) = quotient.split_at_mut(half);
    divide_half(high, &mut rest[half..], (divisor, half), top, limits)?;
    divide_half(low, &mut rest[..half + divisor.len()], (divisor, half), top, limits)
}

/// Finds one half of the quotient with the higher digits of the divisor alone, and then mends it with
/// those below `split`.
fn divide_half(
    quotient: &mut [u64],
    rest: &mut [u64],
    (divisor, split): (&[u64], usize),
    top: TopTwo,
    limits: &Limits,
) -> Result<()> {
    let (low, high) = divisor.split_at(split);
    let upper = &mut rest[split..];
    if compare(&upper[quotient.len()..], high) == Ordering::Less {
        divide_normal(quotient, upper, high, top, limits)?;
    } else {
        // The guess has one digit too many. The largest one that fits is B^k - 1.
        quotient.fill(u64::MAX);
        subtract_from(&mut upper[quotient.len()..], high);
        add_to(upper, high);
    }
    let mut product = vec![0; quotient.len() + split];
    multiply(&mut product, quotient, low, limits)?;
    let mut is_negative = subtract_from(rest, &product);
    while is_negative {
        subtract_one(quotient);
        is_negative = !add_to(rest, divisor);
    }
    Ok(())
}

/// Finds one digit of the quotient after the other, as on paper (Knuth, "The Art of Computer
/// Programming", volume 2, "The classical algorithms").
fn divide_by_digits(quotient: &mut [u64], rest: &mut [u64], divisor: &[u64], top: TopTwo) {
    for (i, quotient) in quotient.iter_mut().enumerate().rev() {
        *quotient = next_digit(&mut rest[i..=i + divisor.len()], divisor, top);
    }
}

/// The quotient of a number with one digit more than the divisor. The remainder takes its place.
#[inline(always)]
fn next_digit(rest: &mut [u64], divisor: &[u64], top: TopTwo) -> u64 {
    let size = divisor.len();
    let highest = u128::from(rest[size]) << 64 | u128::from(rest[size - 1]);
    if highest == top.value {
        let borrow = subtract_multiple(&mut rest[..size], divisor, u64::MAX);
        rest[size] = rest[size].wrapping_sub(borrow);
        return u64::MAX;
    }
    let (digit, left) = top.divide(highest, rest[size - 2]);
    let (low, high) = rest.split_at_mut(size - 2);
    let lower = &divisor[..size - 2];
    let borrow = subtract_multiple(low, lower, digit);
    let (mut left, is_negative) = left.overflowing_sub(u128::from(borrow));
    if is_negative {
        let carry = add_to(low, lower);
        left = left.wrapping_add(top.value).wrapping_add(u128::from(carry));
    }
    (high[0], high[1], high[2]) = (left as u64, (left >> 64) as u64, 0);
    digit.wrapping_sub(u64::from(is_negative))
}

/// Divides a number by another one that is known to divide it, both without zeros at the top. Works from
/// the lowest digit up, where no guess is ever wrong (Jebelean, "An algorithm for exact division", 1993).
pub(crate) fn divide_exactly(quotient: &mut [u64], rest: &mut [u64], divisor: &[u64]) {
    let count = quotient.len();
    let divisor = trim(divisor);
    let divisor = &divisor[..divisor.len().min(count)];
    let inverse = inverse_of_odd(divisor[0]);
    for (i, quotient) in quotient.iter_mut().enumerate() {
        let digit = rest[i].wrapping_mul(inverse);
        let used = divisor.len().min(count - i);
        let borrow = subtract_multiple(&mut rest[i..i + used], &divisor[..used], digit);
        if i + used < count {
            super::subtract_from(&mut rest[i + used..count], &[borrow]);
        }
        *quotient = digit;
    }
}

/// The inverse of an odd number modulo 2^64, by Newton's method.
pub(crate) fn inverse_of_odd(x: u64) -> u64 {
    // This is right in five bits, and each step doubles their number.
    let mut inverse = x.wrapping_mul(3) ^ 2;
    for _ in 0..4 {
        inverse = inverse.wrapping_mul(2u64.wrapping_sub(x.wrapping_mul(inverse)));
    }
    inverse
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Random;

    /// Divides, and checks a = q * d + r with r < d.
    fn check(a: &[u64], d: &[u64]) {
        let (a, d) = (trim(a), trim(d));
        let mut quotient = vec![7; (a.len() + 1).saturating_sub(d.len())];
        let mut rest = vec![7; a.len() + 1];
        if a.len() < d.len() {
            return;
        }
        divide(&mut quotient, &mut rest, a, d, &Limits::none()).unwrap();
        let what = format!("{} digits by {}", a.len(), d.len());
        assert!(rest[d.len()..].iter().all(|&x| x == 0), "{what}");
        assert!(compare(trim(&rest), d) == Ordering::Less, "{what}");
        let mut back = vec![0; quotient.len() + d.len()];
        multiply(&mut back, &quotient, d, &Limits::none()).unwrap();
        assert!(!add_to(&mut back, &rest[..d.len()]), "{what}");
        assert!(trim(&back) == a, "{what}");
    }

    #[test]
    fn quotient_and_remainder() {
        let mut random = Random::new(1);
        for n in [2, 3, 4, 9, 47, 48, 49, 60, 130] {
            for i in 0..54 {
                let m = [n, n + 1, n + 3, 2 * n, 2 * n + 50, 3 * n + 101][i / 9];
                let mut d = random.digits(n, i % 3);
                d[n - 1] = (d[n - 1] >> i).max(1);
                check(&random.digits(m, i / 3 % 3), &d);
            }
        }
    }

    /// Divides a multiple of the divisor and the number below it, where guesses are most often wrong.
    fn check_near_multiple(q: &[u64], d: &[u64]) {
        let mut a = vec![0; q.len() + d.len()];
        multiply(&mut a, q, d, &Limits::none()).unwrap();
        if trim(d).len() >= 2 {
            check(&a, d);
            subtract_one(&mut a);
            check(&a, d);
        }
    }

    #[test]
    fn quotients_near_the_border() {
        let mut random = Random::new(2);
        for n in [2, 3, 50, 100, 200] {
            for kind in 0..9 {
                check_near_multiple(&random.digits(n, kind / 3), &random.digits(n, kind % 3));
            }
        }
    }

    #[test]
    fn one_digit() {
        let mut random = Random::new(3);
        for d in [1, 2, 3, 10, 1 << 32, u64::MAX] {
            let a = random.digits(20, 0);
            let mut quotient = [0; 21];
            let modulus = Modulus::new(d).unwrap();
            let rest = divide_by_digit(&mut quotient[..20], &a, &modulus);
            assert_eq!(rest, remainder_by_digit(&a, &modulus));
            assert_eq!(super::super::multiply_digit(&mut quotient[..20].to_vec(), &a, 1, 0), 0);
            let mut back = vec![0; 20];
            assert_eq!(super::super::multiply_digit(&mut back, &quotient[..20], d, rest), 0);
            assert_eq!(back, a);
        }
    }

    #[test]
    fn exact_quotients() {
        let mut random = Random::new(4);
        for (m, n) in [(1, 1), (5, 1), (1, 5), (7, 7), (30, 11), (11, 30)] {
            let (q, mut d) = (random.digits(m, 0), random.digits(n, 0));
            d[0] |= 1;
            let mut a = vec![0; m + n];
            multiply(&mut a, &q, &d, &Limits::none()).unwrap();
            let mut quotient = vec![0; m];
            divide_exactly(&mut quotient, &mut a, &d);
            assert_eq!(quotient, q);
        }
    }
}
