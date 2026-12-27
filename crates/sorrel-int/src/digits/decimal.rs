//! Decimal text, both ways. Long numbers are cut in two at a power of ten, again and again.

use super::{Divisor, add_to, divide_by_digit, multiply, square, trim, trim_list};
use sorrel_base::{Limits, Result};
use sorrel_word::Modulus;

/// The largest power of ten in one digit, and its exponent.
const CHUNK: u64 = 10_000_000_000_000_000_000;
const PLACES: usize = 19;

/// Numbers of up to this many digits are converted digit by digit.
const SHORT: usize = 24;

/// The powers CHUNK^(first * 2^k), as long as they have at most this many digits.
fn powers(first: usize, digits: usize, limits: &Limits) -> Result<Vec<Vec<u64>>> {
    let mut chunks = vec![0; first];
    chunks.push(1);
    let mut power = read_short(&chunks);
    trim_list(&mut power);
    let mut list = Vec::new();
    while power.len() <= digits {
        let mut next = vec![0; 2 * power.len()];
        square(&mut next, &power, limits)?;
        trim_list(&mut next);
        list.push(std::mem::replace(&mut power, next));
    }
    Ok(list)
}

/// Writes a number without zeros at the top in decimal.
pub(crate) fn to_decimal(x: &[u64], limits: &Limits) -> Result<String> {
    if x.is_empty() {
        return Ok("0".into());
    }
    let first = SHORT / 2;
    let divisors: Vec<Divisor> = powers(first, x.len().div_ceil(2), limits)?
        .iter()
        .map(|power| Divisor::new(power))
        .collect();
    let mut text = Vec::with_capacity(x.len() * 20);
    write(&mut text, x, &divisors, 0, limits)?;
    let start = text.iter().position(|&c| c != b'0').unwrap_or(0);
    Ok(text[start..].iter().map(|&c| char::from(c)).collect())
}

/// Writes at least so many places, with zeros in front.
fn write(
    text: &mut Vec<u8>,
    x: &[u64],
    divisors: &[Divisor],
    places: usize,
    limits: &Limits,
) -> Result<()> {
    let x = trim(x);
    let Some((divisor, smaller)) = divisors.split_last().filter(|_| x.len() > SHORT) else {
        write_short(text, x, places);
        return Ok(());
    };
    if x.len() < divisor.len() {
        return write(text, x, smaller, places, limits);
    }
    limits.check()?;
    let low_places = (SHORT / 2 * PLACES) << smaller.len();
    let mut quotient = vec![0; x.len() + 1 - divisor.len()];
    let mut rest = vec![0; x.len() + 1];
    divisor.divide(&mut quotient, &mut rest, x, limits)?;
    // The quotient can still be longer than this power.
    write(text, &quotient, divisors, places.saturating_sub(low_places), limits)?;
    write(text, &rest[..divisor.len()], smaller, low_places, limits)
}

fn write_short(text: &mut Vec<u8>, x: &[u64], places: usize) {
    let chunk = Modulus::new(CHUNK).unwrap_or_else(|_| unreachable!("ten to some power"));
    let (mut left, mut chunks) = (x.to_vec(), Vec::new());
    while !left.is_empty() {
        let mut next = vec![0; left.len()];
        chunks.push(divide_by_digit(&mut next, &left, &chunk));
        trim_list(&mut next);
        left = next;
    }
    let count = places.max(PLACES * chunks.len());
    text.resize(text.len() + count, b'0');
    let end = text.len();
    for (i, mut chunk) in chunks.into_iter().enumerate() {
        let last = end - i * PLACES;
        for c in text[last - PLACES..last].iter_mut().rev() {
            *c = b'0' + (chunk % 10) as u8;
            chunk /= 10;
        }
    }
}

/// Reads decimal places, which have to be the characters 0 to 9.
pub(crate) fn from_decimal(text: &[u8], limits: &Limits) -> Result<Vec<u64>> {
    let chunk = |part: &[u8]| part.iter().fold(0, |x, &c| 10 * x + u64::from(c - b'0'));
    let mut chunks: Vec<u64> = text.rchunks(PLACES).map(chunk).collect();
    let powers = powers(SHORT / 2, chunks.len().div_ceil(2), limits)?;
    let mut x = read(&mut chunks, &powers, limits)?;
    trim_list(&mut x);
    Ok(x)
}

/// The number with these digits to the base CHUNK, lowest first.
fn read(chunks: &mut [u64], powers: &[Vec<u64>], limits: &Limits) -> Result<Vec<u64>> {
    let Some((power, smaller)) = powers.split_last().filter(|_| chunks.len() > SHORT) else {
        return Ok(read_short(chunks));
    };
    let split = (SHORT / 2) << smaller.len();
    if chunks.len() <= split {
        return read(chunks, smaller, limits);
    }
    limits.check()?;
    let (low, high) = chunks.split_at_mut(split);
    let (low, high) = (read(low, smaller, limits)?, read(high, smaller, limits)?);
    let mut x = vec![0; high.len() + power.len() + 1];
    multiply(&mut x[..high.len() + power.len()], &high, power, limits)?;
    add_to(&mut x, trim(&low));
    Ok(x)
}

fn read_short(chunks: &[u64]) -> Vec<u64> {
    let mut x: Vec<u64> = Vec::with_capacity(chunks.len());
    for &chunk in chunks.iter().rev() {
        let mut carry = chunk;
        for digit in &mut x {
            (*digit, carry) = digit.carrying_mul(CHUNK, carry);
        }
        x.push(carry);
    }
    x
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Random;

    /// One decimal place after the other.
    fn slow(x: &[u64]) -> String {
        let ten = Modulus::new(10).unwrap();
        let (mut left, mut text) = (x.to_vec(), String::new());
        while !trim(&left).is_empty() {
            let mut next = vec![0; left.len()];
            text.insert(0, char::from(b'0' + divide_by_digit(&mut next, &left, &ten) as u8));
            left = next;
        }
        if text.is_empty() { "0".into() } else { text }
    }

    #[test]
    fn both_ways() {
        let mut random = Random::new(1);
        for count in [0, 1, 2, 12, 23, 24, 25, 26, 47, 48, 49, 50, 97, 150, 300] {
            for kind in 0..3 {
                let mut x = random.digits(count, kind);
                trim_list(&mut x);
                let text = to_decimal(&x, &Limits::none()).unwrap();
                assert!(text == slow(&x), "{count} digits, kind {kind}");
                assert!(from_decimal(text.as_bytes(), &Limits::none()).unwrap() == x);
            }
        }
    }

    #[test]
    fn powers_of_ten() {
        for places in [1, 18, 19, 20, 38, 455, 456, 457, 912, 5000] {
            let text = format!("1{}", "0".repeat(places));
            let x = from_decimal(text.as_bytes(), &Limits::none()).unwrap();
            assert_eq!(to_decimal(&x, &Limits::none()).unwrap(), text);
            let mut below = x.clone();
            super::super::subtract_one(&mut below);
            trim_list(&mut below);
            assert_eq!(to_decimal(&below, &Limits::none()).unwrap(), "9".repeat(places));
        }
    }

    #[test]
    fn zeros_in_front() {
        let text = format!("{}7", "0".repeat(1000));
        assert_eq!(from_decimal(text.as_bytes(), &Limits::none()).unwrap(), [7]);
    }
}
