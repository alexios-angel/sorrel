//! Doubles for integer vectors: each row is scaled by its own power of two, so that rows of very
//! different lengths still fit.

use sorrel_int::Integer;

/// 2^k, for -1022 <= k <= 1023.
fn power_of_two(k: i64) -> f64 {
    f64::from_bits(((k + 1023) as u64) << 52)
}

/// x * 2^k. It is exact unless the result is too large, which gives an infinity, or smaller than the
/// smallest normal double.
pub(crate) fn times_power_of_two(mut x: f64, k: i64) -> f64 {
    // A double times 2^2200 is infinite or zero, so larger steps change nothing.
    let mut k = k.clamp(-2200, 2200);
    while k > 1023 {
        x *= power_of_two(1023);
        k -= 1023;
    }
    while k < -1022 {
        x *= power_of_two(-1022);
        k += 1022;
    }
    x * power_of_two(k)
}

/// x * 2^k for an integer x, rounded to the nearest double when that is a normal one.
pub(crate) fn scaled(x: &Integer, k: i64) -> f64 {
    if let Some(small) = x.to_i64() {
        return times_power_of_two(small as f64, k);
    }
    let (size, exponent) = x.to_f64_parts();
    let size = if x.is_negative() { -size } else { size };
    times_power_of_two(size, k + exponent as i64)
}

/// The number of bits of the largest entry.
pub(crate) fn most_bits(row: &[Integer]) -> i64 {
    row.iter().map(Integer::bits).max().unwrap_or(0) as i64
}

/// The row times 2^-e in doubles, where e is the number of bits of its largest entry, and e. Each
/// entry is then below 1, and the largest one is at least 1/2.
pub(crate) fn approximate(row: &[Integer], out: &mut Vec<f64>) -> i64 {
    let exponent = most_bits(row);
    out.clear();
    out.extend(row.iter().map(|x| scaled(x, -exponent)));
    exponent
}

/// The sum of the products, added up from the left.
#[inline]
pub(crate) fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).fold(0.0, |sum, (x, y)| sum + x * y)
}

/// The integer nearest to x * 2^k, as m * 2^s with a whole double m and s >= 0. When x * 2^k is
/// too large for a double, m has the 53 bits of x.
pub(crate) fn nearest(x: f64, k: i64) -> (f64, i64) {
    let product = times_power_of_two(x, k);
    if product.is_finite() {
        return (product.round(), 0);
    }
    // A normal double is a whole number of 53 bits times 2^(e - 52), where 2^e <= |x| < 2^(e + 1).
    let e = ((x.to_bits() >> 52) & 0x7ff) as i64 - 1023;
    (times_power_of_two(x, 52 - e), e - 52 + k)
}
