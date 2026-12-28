//! Arithmetic on lists of 64-bit digits, the lowest digit first. Signs come later, in `Integer`.

mod decimal;
mod divide;
mod gcd;
mod multiply;

pub(crate) use decimal::{from_decimal, to_decimal};
pub(crate) use divide::{
    Divisor, divide, divide_by_digit, divide_exactly, inverse_of_odd, remainder_by_digit,
};
pub(crate) use gcd::{cofactors, gcd, gcd_words, halfway};
pub(crate) use multiply::{multiply, square};

use std::cmp::Ordering;

/// The digits without the zeros at the top.
#[inline]
pub(crate) fn trim(x: &[u64]) -> &[u64] {
    let used = x.iter().rposition(|&digit| digit != 0).map_or(0, |last| last + 1);
    &x[..used]
}

/// Takes the zeros at the top away.
pub(crate) fn trim_list(x: &mut Vec<u64>) {
    x.truncate(trim(x).len());
}

/// Compares two numbers without zeros at the top.
#[inline]
pub(crate) fn compare(a: &[u64], b: &[u64]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

/// How many bits a number without zeros at the top has.
#[inline]
pub(crate) fn bits(x: &[u64]) -> usize {
    x.last().map_or(0, |top| 64 * x.len() - top.leading_zeros() as usize)
}

/// `a + b`, for a `b` that is not longer than `a`. `out` is as long as `a`, and the carry comes back.
#[inline]
pub(crate) fn add(out: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let mut carry = false;
    let (low, high) = out.split_at_mut(b.len());
    for ((out, &a), &b) in low.iter_mut().zip(a).zip(b) {
        (*out, carry) = a.carrying_add(b, carry);
    }
    for (out, &a) in high.iter_mut().zip(&a[b.len()..]) {
        (*out, carry) = a.overflowing_add(u64::from(carry));
    }
    carry
}

/// `a - b`, for a `b` that is not longer than `a`. `out` is as long as `a`, and the borrow comes back.
#[inline]
pub(crate) fn subtract(out: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let mut borrow = false;
    let (low, high) = out.split_at_mut(b.len());
    for ((out, &a), &b) in low.iter_mut().zip(a).zip(b) {
        (*out, borrow) = a.borrowing_sub(b, borrow);
    }
    for (out, &a) in high.iter_mut().zip(&a[b.len()..]) {
        (*out, borrow) = a.overflowing_sub(u64::from(borrow));
    }
    borrow
}

/// `sum += b`, for a `b` that is not longer than `sum`.
#[inline]
pub(crate) fn add_to(sum: &mut [u64], b: &[u64]) -> bool {
    let mut carry = false;
    let (low, high) = sum.split_at_mut(b.len());
    for (sum, &b) in low.iter_mut().zip(b) {
        (*sum, carry) = sum.carrying_add(b, carry);
    }
    carry && add_one(high)
}

/// `rest -= b`, for a `b` that is not longer than `rest`.
#[inline]
pub(crate) fn subtract_from(rest: &mut [u64], b: &[u64]) -> bool {
    let mut borrow = false;
    let (low, high) = rest.split_at_mut(b.len());
    for (rest, &b) in low.iter_mut().zip(b) {
        (*rest, borrow) = rest.borrowing_sub(b, borrow);
    }
    borrow && subtract_one(high)
}

/// Adds one, and says whether there was no room for the carry.
#[inline]
pub(crate) fn add_one(x: &mut [u64]) -> bool {
    for digit in x {
        *digit = digit.wrapping_add(1);
        if *digit != 0 {
            return false;
        }
    }
    true
}

/// Subtracts one, and says whether the number was zero.
#[inline]
pub(crate) fn subtract_one(x: &mut [u64]) -> bool {
    for digit in x {
        let was = *digit;
        *digit = was.wrapping_sub(1);
        if was != 0 {
            return false;
        }
    }
    true
}

/// `|a - b|` for lists of the same length, or a `b` that is shorter. Says whether `b` was larger.
pub(crate) fn difference(out: &mut [u64], a: &[u64], b: &[u64]) -> bool {
    let is_less = trim(a).len() < trim(b).len() || compare(trim(a), trim(b)) == Ordering::Less;
    if is_less {
        let used = trim(b).len();
        subtract(&mut out[..used], &b[..used], &a[..used]);
        out[used..].fill(0);
    } else {
        subtract(out, a, b);
    }
    is_less
}

/// `a * digit + carry`. The top digit comes back.
#[inline]
pub(crate) fn multiply_digit(out: &mut [u64], a: &[u64], digit: u64, mut carry: u64) -> u64 {
    for (out, &a) in out.iter_mut().zip(a) {
        (*out, carry) = a.carrying_mul(digit, carry);
    }
    carry
}

/// `sum += a * digit` over the length of `a`. The top digit comes back.
#[inline]
pub(crate) fn add_multiple(sum: &mut [u64], a: &[u64], digit: u64) -> u64 {
    let mut carry = 0;
    for (sum, &a) in sum.iter_mut().zip(a) {
        (*sum, carry) = a.carrying_mul_add(digit, *sum, carry);
    }
    carry
}

/// `rest -= a * digit` over the length of `a`. What has to be borrowed above comes back.
#[inline]
pub(crate) fn subtract_multiple(rest: &mut [u64], a: &[u64], digit: u64) -> u64 {
    let mut carry = 0;
    for (rest, &a) in rest.iter_mut().zip(a) {
        let (low, high) = a.carrying_mul(digit, carry);
        let borrow;
        (*rest, borrow) = rest.overflowing_sub(low);
        // The product and the carry are at most 2^128 - 2^64, so this can't overflow.
        carry = high + u64::from(borrow);
    }
    carry
}

/// Moves a number up by less than 64 bits. The bits that don't fit come back.
#[inline]
pub(crate) fn shift_left(out: &mut [u64], a: &[u64], shift: u32) -> u64 {
    if shift == 0 {
        out[..a.len()].copy_from_slice(a);
        return 0;
    }
    let mut below = 0;
    for (out, &a) in out.iter_mut().zip(a) {
        *out = a << shift | below;
        below = a >> (64 - shift);
    }
    below
}

/// Moves a number down by less than 64 bits.
#[inline]
pub(crate) fn shift_right(x: &mut [u64], shift: u32) {
    if shift == 0 {
        return;
    }
    let mut above = 0;
    for x in x.iter_mut().rev() {
        (*x, above) = (*x >> shift | above, *x << (64 - shift));
    }
}
