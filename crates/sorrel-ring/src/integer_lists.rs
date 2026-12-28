//! Products of polynomials and matrices with integer entries.

use crate::lists::{check_shape, transposed};
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_word::multiply_integers;

/// The most bits of any number in the list, without its sign.
pub(crate) fn most_bits(list: &[Integer]) -> usize {
    list.iter().map(Integer::bits).max().unwrap_or(0)
}

/// The numbers as `i64`, if all of them fit.
fn small(list: &[Integer]) -> Option<Vec<i64>> {
    list.iter().map(Integer::to_i64).collect()
}

/// The sum of `a[i] * b[i]` when it is known to stay below 2^127.
#[inline]
fn small_dot(a: &[i64], b: &[i64]) -> i128 {
    a.iter().zip(b).map(|(&a, &b)| i128::from(a) * i128::from(b)).fold(0, i128::wrapping_add)
}

/// Up to so many digits for the shorter factor, one long product is faster than the transform of all
/// coefficients. Measured with 20 to 190 bits, with and without AVX2.
const PACKED: usize = 330;

/// The product of two polynomials, by one of three methods: one dot product for each coefficient when
/// one of them is short, one long product when both together are short or the numbers are long, and the
/// transform otherwise.
pub(crate) fn mul_polys(a: &[Integer], b: &[Integer], limits: &Limits) -> Result<Vec<Integer>> {
    let short = a.len().min(b.len());
    if short == 0 {
        return Ok(Vec::new());
    }
    let bits = (most_bits(a), most_bits(b));
    let count = a.len() + b.len() - 1;
    if bits.0 + bits.1 + short.ilog2() as usize + 1 < 127
        && short < 60
        && let (Some(a), Some(b)) = (small(a), small(b))
    {
        let sums = by_columns(&a, &b, small_dot, limits)?;
        return Ok(sums.into_iter().map(Integer::from).collect());
    }
    if short < 8 {
        return by_columns(a, b, Integer::dot, limits);
    }
    // Each coefficient of the product, its sign, and one bit to spare.
    let width = bits.0 + bits.1 + short.ilog2() as usize + 3;
    let mut out = Vec::with_capacity(count);
    let each =
        |is_negative: bool, digits: &[u64]| out.push(Integer::from_digits(is_negative, digits));
    if short * width > 64 * PACKED && multiply_integers((a, bits.0), (b, bits.1), limits, each)? {
        return Ok(out);
    }
    let product = pack(a, width).multiply(&pack(b, width), limits)?;
    Ok(unpack(&product, width, count))
}

/// One dot product for each coefficient.
fn by_columns<T: Clone, S>(
    a: &[T],
    b: &[T],
    dot: impl Fn(&[T], &[T]) -> S,
    limits: &Limits,
) -> Result<Vec<S>> {
    let backwards: Vec<T> = b.iter().rev().cloned().collect();
    let mut out = Vec::with_capacity(a.len() + b.len() - 1);
    for place in 0..a.len() + b.len() - 1 {
        if place % 64 == 63 {
            limits.check()?;
        }
        let first = (place + 1).saturating_sub(b.len());
        let part = &a[first..a.len().min(place + 1)];
        out.push(dot(part, &backwards[first + b.len() - 1 - place..]));
    }
    Ok(out)
}

/// Two numbers whose quotient is the value of a polynomial at p / q. The second one is a power of q.
///
/// Horner's method would multiply a long number by a short one in every step. This one does so only in
/// short blocks, and then joins two of them at a time, so that long numbers meet long ones.
pub(crate) fn value(
    f: &[Integer],
    [p, q]: [&Integer; 2],
    limits: &Limits,
) -> Result<(Integer, Integer)> {
    let levels = (f.len() / 16).checked_ilog2().unwrap_or(0);
    let size = f.len().div_ceil(1 << levels).max(1);
    let mut parts: Vec<Integer> =
        f.chunks(size).map(|block| block_value(block, [p, q], size)).collect();
    let mut below = q.power_within(size as u64 - 1, limits)?;
    let mut powers = [p.power_within(size as u64, limits)?, q.power_within(size as u64, limits)?];
    while parts.len() > 1 {
        let join = |pair: &[Integer]| {
            let low = pair[0].multiply(&powers[1], limits)?;
            Ok(match pair.get(1) {
                Some(high) => low + high.multiply(&powers[0], limits)?,
                None => low,
            })
        };
        parts = parts.chunks(2).map(join).collect::<Result<_>>()?;
        below = below.multiply(&powers[1], limits)?;
        if parts.len() > 1 {
            powers = [powers[0].power_within(2, limits)?, powers[1].power_within(2, limits)?];
        }
    }
    Ok((parts.pop().unwrap_or(Integer::ZERO), below))
}

/// The sum of all `f[i] * p^i * q^(size - 1 - i)`.
fn block_value(f: &[Integer], [p, q]: [&Integer; 2], size: usize) -> Integer {
    let mut power = q.power((size - f.len()) as u64);
    let mut sum = Integer::ZERO;
    for c in f.iter().rev() {
        let mut next = c * &power;
        next.add_product(&sum, p);
        sum = next;
        if !q.is_one() {
            power *= q;
        }
    }
    sum
}

/// The value of a polynomial at 2^width. So many products become a single one (Kronecker, 1882).
fn pack(list: &[Integer], width: usize) -> Integer {
    let digits = (list.len() * width).div_ceil(64) + 1;
    // The coefficients above zero and those below, which don't disturb each other this way.
    let mut sums = [vec![0u64; digits], vec![0u64; digits]];
    for (i, x) in list.iter().enumerate() {
        x.with_digits(|is_negative, digits| {
            put_at(&mut sums[usize::from(is_negative)], i * width, digits);
        });
    }
    Integer::from_digits(false, &sums[0]) - Integer::from_digits(false, &sums[1])
}

/// Writes a number to a place where there are only zeros so far.
fn put_at(out: &mut [u64], place: usize, digits: &[u64]) {
    let out = &mut out[place / 64..];
    for (i, &digit) in digits.iter().enumerate() {
        let moved = u128::from(digit) << (place % 64);
        out[i] |= moved as u64;
        out[i + 1] |= (moved >> 64) as u64;
    }
}

/// The coefficients of a polynomial whose value at 2^width this is. Each is below 2^(width - 1) in size.
fn unpack(value: &Integer, width: usize, count: usize) -> Vec<Integer> {
    let (half, whole) = (&Integer::ONE << (width - 1), &Integer::ONE << width);
    // A negative coefficient has borrowed one from the next.
    let mut has_borrowed = false;
    let mut next = |digits: &[u64], i: usize| {
        let x = bits_of(digits, i * width, width) + i64::from(has_borrowed);
        has_borrowed = x >= half;
        if has_borrowed { x - &whole } else { x }
    };
    value.with_digits(|is_negative, digits| {
        let sign = |x: Integer| if is_negative { -x } else { x };
        (0..count).map(|i| sign(next(digits, i))).collect()
    })
}

/// The number made of `width` bits from a place on.
fn bits_of(digits: &[u64], place: usize, width: usize) -> Integer {
    let (first, shift) = (place / 64, (place % 64) as u32);
    let digit = |i: usize| digits.get(i).copied().unwrap_or(0);
    let mut out: Vec<u64> = (0..width.div_ceil(64))
        .map(|i| {
            let wide = u128::from(digit(first + i + 1)) << 64 | u128::from(digit(first + i));
            (wide >> shift) as u64
        })
        .collect();
    if let (Some(top), rest @ 1..) = (out.last_mut(), width % 64) {
        *top &= (1 << rest) - 1;
    }
    Integer::from_digits(false, &out)
}

/// The product of two matrices, see [`Ring::mul_matrices`](crate::Ring::mul_matrices).
pub(crate) fn mul_matrices(
    shape: [usize; 3],
    a: &[Integer],
    b: &[Integer],
    limits: &Limits,
) -> Result<Vec<Integer>> {
    check_shape(shape, a, b)?;
    let [rows, middle, columns] = shape;
    if middle == 0 {
        return Ok(vec![Integer::ZERO; rows * columns]);
    }
    let turned = transposed(columns, b);
    if most_bits(a) + most_bits(b) + middle.ilog2() as usize + 1 < 127
        && let (Some(a), Some(b)) = (small(a), small(&turned))
    {
        return each_entry(middle, &a, &b, |a, b| Integer::from(small_dot(a, b)), limits);
    }
    each_entry(middle, a, &turned, Integer::dot, limits)
}

/// One dot product for each row of `a` and each row of `b`.
fn each_entry<T>(
    length: usize,
    a: &[T],
    b: &[T],
    dot: impl Fn(&[T], &[T]) -> Integer,
    limits: &Limits,
) -> Result<Vec<Integer>> {
    let mut out = Vec::with_capacity(a.len() / length * (b.len() / length));
    for row in a.chunks_exact(length) {
        limits.check()?;
        out.extend(b.chunks_exact(length).map(|column| dot(row, column)));
    }
    Ok(out)
}
