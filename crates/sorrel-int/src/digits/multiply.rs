//! Products: digit by digit for short numbers, Karatsuba's method for longer ones, and the transform
//! above that.

use super::{add, add_multiple, add_to, difference, multiply_digit, subtract_from};
use sorrel_base::{Limits, Result};
use sorrel_word::multiply_digits;

/// From this many digits on, three products of half the length are faster than one digit by digit.
const KARATSUBA: usize = 28;
/// From this many digits on, the transform is faster.
const TRANSFORM: usize = 400;

/// `a * b` into `out`, which has room for the digits of both.
pub(crate) fn multiply(out: &mut [u64], a: &[u64], b: &[u64], limits: &Limits) -> Result<()> {
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    if b.len() < KARATSUBA {
        by_digits(out, a, b);
        return Ok(());
    }
    // Two of a kind are done as they are. A long number is cut into pieces as long as the short one,
    // unless the transform can take it whole.
    if b.len() >= TRANSFORM && a.len() <= 4 * b.len() {
        return multiply_digits(out, a, b, limits);
    }
    if a.len() == b.len() {
        karatsuba(out, a, b, &mut vec![0; scratch(a.len())]);
        return Ok(());
    }
    out.fill(0);
    let mut product = vec![0; 2 * b.len()];
    for (i, piece) in a.chunks(b.len()).enumerate() {
        limits.check()?;
        let product = &mut product[..piece.len() + b.len()];
        multiply(product, piece, b, limits)?;
        add_to(&mut out[i * b.len()..], product);
    }
    Ok(())
}

/// `a * a` into `out`, which has room for twice the digits.
pub(crate) fn square(out: &mut [u64], a: &[u64], limits: &Limits) -> Result<()> {
    if a.len() < 2 * KARATSUBA {
        square_by_digits(out, a);
        Ok(())
    } else {
        multiply(out, a, a, limits)
    }
}

/// Digit by digit, two rows in one pass, which loads and stores half as often. `b` is not longer than
/// `a`.
fn by_digits(out: &mut [u64], a: &[u64], b: &[u64]) {
    if let &[digit] = b {
        out[a.len()] = multiply_digit(out, a, digit, 0);
        return;
    }
    out[..a.len()].fill(0);
    let (pairs, last) = b.as_chunks::<2>();
    for (i, &digits) in pairs.iter().enumerate() {
        add_two_rows(&mut out[2 * i..], a, digits);
    }
    if let &[digit] = last {
        let (row, rest) = out[b.len() - 1..].split_at_mut(a.len());
        rest[0] = add_multiple(row, a, digit);
    }
}

/// `out += a * (low + high * 2^64)`, where the two digits above `a` are new.
#[inline(always)]
fn add_two_rows(out: &mut [u64], a: &[u64], [low, high]: [u64; 2]) {
    let (row, rest) = out.split_at_mut(a.len());
    let (mut one, mut two, mut before) = (0u64, 0u64, 0u64);
    for (out, &a) in row.iter_mut().zip(a) {
        let sum;
        (sum, one) = a.carrying_mul_add(low, *out, one);
        (*out, two) = before.carrying_mul_add(high, sum, two);
        before = a;
    }
    (rest[0], rest[1]) = before.carrying_mul_add(high, one, two);
}

/// The products of different digits come up twice, so they are computed once and doubled.
fn square_by_digits(out: &mut [u64], a: &[u64]) {
    let Some((&first, rest)) = a.split_first() else { return };
    out[0] = 0;
    out[a.len()] = multiply_digit(&mut out[1..], rest, first, 0);
    for i in 1..a.len() {
        let (row, top) = out[2 * i + 1..].split_at_mut(a.len() - 1 - i);
        top[0] = add_multiple(row, &a[i + 1..], a[i]);
    }
    double_and_add_squares(out, a);
}

fn double_and_add_squares(out: &mut [u64], a: &[u64]) {
    let (mut below, mut carry) = (0, false);
    for (pair, &a) in out.as_chunks_mut::<2>().0.iter_mut().zip(a) {
        let (low, high) = a.carrying_mul(a, 0);
        let doubled = [pair[0] << 1 | below, pair[1] << 1 | pair[0] >> 63];
        below = pair[1] >> 63;
        (pair[0], carry) = doubled[0].carrying_add(low, carry);
        (pair[1], carry) = doubled[1].carrying_add(high, carry);
    }
}

/// How many digits `karatsuba` needs to work.
fn scratch(digits: usize) -> usize {
    // Each level takes four halves and at most five digits, and there are fewer than 64 levels.
    4 * digits + 320
}

/// Karatsuba and Ofman, 1962: with a = a0 + a1 * x and b = b0 + b1 * x, the middle of the product is
/// a0 * b0 + a1 * b1 - (a0 - a1) * (b0 - b1).
fn karatsuba(out: &mut [u64], a: &[u64], b: &[u64], scratch: &mut [u64]) {
    if a.len() < KARATSUBA {
        return by_digits(out, a, b);
    }
    let half = a.len().div_ceil(2);
    let ((a0, a1), (b0, b1)) = (a.split_at(half), b.split_at(half));
    let (middle, scratch) = scratch.split_at_mut(2 * half);
    let (left, right) = out[..2 * half].split_at_mut(half);
    let is_negative = difference(left, a0, a1) != difference(right, b0, b1);
    karatsuba(middle, left, right, scratch);
    karatsuba(&mut out[..2 * half], a0, b0, scratch);
    karatsuba(&mut out[2 * half..], a1, b1, scratch);
    add_middle(out, middle, is_negative, &mut scratch[..=2 * half]);
}

/// Adds the sum of the two outer products, minus the one in the middle, half a length up.
fn add_middle(out: &mut [u64], middle: &[u64], is_negative: bool, sum: &mut [u64]) {
    let (low, high) = out.split_at(middle.len());
    sum[middle.len()] = u64::from(add(&mut sum[..middle.len()], low, high));
    if is_negative {
        add_to(sum, middle);
    } else {
        subtract_from(sum, middle);
    }
    // The product fits, so what is cut off here is zero.
    let place = middle.len() / 2;
    let used = sum.len().min(out.len() - place);
    add_to(&mut out[place..], &sum[..used]);
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Random;

    fn slow(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut out = vec![0; a.len() + b.len()];
        for (i, &digit) in b.iter().enumerate() {
            out[i + a.len()] = add_multiple(&mut out[i..], a, digit);
        }
        out
    }

    fn check(a: &[u64], b: &[u64]) {
        let (expected, mut out) = (slow(a, b), vec![7; a.len() + b.len()]);
        multiply(&mut out, a, b, &Limits::none()).unwrap();
        assert!(out == expected, "{} by {} digits", a.len(), b.len());
        multiply(&mut out, b, a, &Limits::none()).unwrap();
        assert!(out == expected, "{} by {} digits", b.len(), a.len());
        let mut out = vec![7; 2 * a.len()];
        square(&mut out, a, &Limits::none()).unwrap();
        assert!(out == slow(a, a), "square of {} digits", a.len());
    }

    #[test]
    fn all_methods_agree() {
        let mut random = Random::new(1);
        let lengths =
            [0, 1, 2, 3, 4, 7, 16, 27, 28, 29, 31, 55, 56, 57, 64, 100, 113, 200, 399, 777];
        let pairs = lengths.iter().flat_map(|&m| lengths.iter().map(move |&n| (m, n)));
        for (m, n) in pairs.filter(|(m, n)| m >= n).chain([(9_000, 450)]) {
            for kind in 0..3 {
                check(&random.digits(m, kind), &random.digits(n, kind));
            }
        }
    }
}
