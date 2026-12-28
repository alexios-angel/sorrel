//! Continued fractions of rationals and of quadratic irrationals, and Egyptian fractions.

use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use std::collections::HashMap;

/// The terms of the continued fraction of (p + sqrt(d)) / q, and the part that repeats for ever.
///
/// A rational number, where d is zero or a square, has no repeating part. Every other quadratic
/// irrational has one (Lagrange, 1770), which is found as soon as a pair (p, q) comes back.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let (terms, period) =
///     sorrel_prime::continued_fraction(&Integer::from(3), &Integer::from(2), &Integer::from(7), &Limits::none())
///         .unwrap();
/// let values = |x: Vec<Integer>| -> Vec<i64> { x.iter().map(|t| t.to_i64().unwrap()).collect() };
/// assert_eq!((values(terms), values(period)), (vec![2], vec![1, 4, 1, 1]));
/// ```
pub fn continued_fraction(
    p: &Integer,
    q: &Integer,
    d: &Integer,
    limits: &Limits,
) -> Result<(Vec<Integer>, Vec<Integer>)> {
    if d.is_negative() {
        return Err(Error::invalid("a continued fraction of a number that is not real"));
    }
    if q.is_zero() {
        return Err(Error::invalid("a continued fraction with zero below the line"));
    }
    let (root, is_square) = d.root(2, limits)?;
    if is_square {
        let whole = Fraction::new(p + root, q.clone())?;
        return Ok((of_fraction(&whole, limits)?, Vec::new()));
    }
    periodic(p.clone(), q.clone(), d.clone(), limits)
}

/// The terms of a quadratic irrational, until a pair of numbers comes back. The first term is the
/// only one that can be negative, because every later number is above one.
fn periodic(
    mut p: Integer,
    mut q: Integer,
    mut d: Integer,
    limits: &Limits,
) -> Result<(Vec<Integer>, Vec<Integer>)> {
    // Every step needs q to divide d - p^2, which scaling by q brings about. The root is then taken
    // q times, so below zero it changes sides: (p + sqrt(d)) / q is (p q - sqrt(d q^2)) / q^2.
    let mut adds_root = true;
    if (&d - &p * &p).checked_quotient(&q).is_none() {
        adds_root = !q.is_negative();
        (d, p, q) = (&d * &q * &q, &p * &q, &q * &q);
    }
    let (root, _) = d.root(2, limits)?;
    // The whole part of the numerator. A root that is taken away rounds the other way, because it
    // is never whole itself.
    let above = if adds_root { root } else { -root - 1 };
    let mut terms: Vec<Integer> = Vec::new();
    let mut seen: HashMap<(Integer, Integer), usize> = HashMap::new();
    // A period can be about as long as the root of d, so its memory is asked for as it doubles.
    let mut rooms = Vec::new();
    while !seen.contains_key(&(p.clone(), q.clone())) {
        limits.check()?;
        if terms.len() >= 1024 && terms.len().is_power_of_two() {
            rooms.push(limits.room(terms.len().saturating_mul(256 + d.bits()))?);
        }
        seen.insert((p.clone(), q.clone()), terms.len());
        let term = whole_part(&p + &above, &q)?;
        p = &term * &q - &p;
        q = (&d - &p * &p).exact_quotient(&q);
        terms.push(term);
    }
    let first = seen[&(p, q)];
    let period = terms.split_off(first);
    Ok((terms, period))
}

/// The whole part of a number that is never whole, from the whole part `above` of its numerator.
/// Dividing by a negative number rounds the numerator the other way, so it is turned around first.
fn whole_part(above: Integer, q: &Integer) -> Result<Integer> {
    match q.is_negative() {
        false => Ok(above.div_rem(q)?.0),
        true => Ok((-above - 1).div_rem(&-q.clone())?.0),
    }
}

/// The terms of the continued fraction of a rational number, which stop.
fn of_fraction(x: &Fraction, limits: &Limits) -> Result<Vec<Integer>> {
    let mut terms = Vec::new();
    let mut rest = x.clone();
    loop {
        limits.check()?;
        let whole = rest.floor();
        terms.push(whole.clone());
        rest = &rest - &Fraction::from(whole);
        if rest.is_zero() {
            return Ok(terms);
        }
        rest = rest.inverse()?;
    }
}

/// The fractions that the terms of a continued fraction come to, one term at a time.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::{Fraction, Integer};
/// let terms: Vec<Integer> = [0, 2, 1, 2].iter().map(|&t| Integer::from(t)).collect();
/// let found = sorrel_prime::convergents(&terms, &Limits::none()).unwrap();
/// assert_eq!(found.last(), Fraction::new(3, 8).ok().as_ref());
/// ```
pub fn convergents(terms: &[Integer], limits: &Limits) -> Result<Vec<Fraction>> {
    let mut found = Vec::new();
    let (mut above, mut below) = ((Integer::ONE, Integer::ZERO), (Integer::ZERO, Integer::ONE));
    for term in terms {
        limits.check()?;
        above = (&above.1 + term * &above.0, above.0);
        below = (&below.1 + term * &below.0, below.0);
        found.push(Fraction::new(above.0.clone(), below.0.clone())?);
    }
    Ok(found)
}

/// The denominators of unit fractions that add up to a positive rational number, taking the largest
/// unit fraction below the rest at every step (Fibonacci and Sylvester, "greedy").
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::{Fraction, Integer};
/// let parts = sorrel_prime::egyptian_fraction(&Fraction::new(3, 7).unwrap(), &Limits::none());
/// let values: Vec<i64> = parts.unwrap().iter().map(|d| d.to_i64().unwrap()).collect();
/// assert_eq!(values, [3, 11, 231]);
/// ```
pub fn egyptian_fraction(x: &Fraction, limits: &Limits) -> Result<Vec<Integer>> {
    if x.is_zero() || x.is_negative() {
        return Err(Error::invalid("an Egyptian fraction of a number that is not positive"));
    }
    let (above, below) = (x.numerator(), x.denominator());
    if below.is_one() && above == &Integer::from(2) {
        return Ok([1, 2, 3, 6].iter().map(|&d| Integer::from(d)).collect());
    }
    if above == &(below + 1) {
        return Ok(vec![Integer::ONE, below.clone()]);
    }
    let (mut parts, rest) = harmonic(x, limits)?;
    if rest.is_zero() {
        return Ok(parts);
    }
    greedy(rest.numerator().clone(), rest.denominator().clone(), &mut parts, limits)?;
    Ok(parts)
}

/// Takes 1, 1/2, 1/3 and so on from the number as long as they fit, which every method agrees on.
fn harmonic(x: &Fraction, limits: &Limits) -> Result<(Vec<Integer>, Fraction)> {
    let mut parts = Vec::new();
    let mut rest = x.clone();
    let mut step = Integer::ONE;
    while let Ok(unit) = Fraction::new(Integer::ONE, step.clone()) {
        limits.check()?;
        let left = &rest - &unit;
        if left.is_negative() {
            return Ok((parts, rest));
        }
        parts.push(step.clone());
        (rest, step) = (left, step + 1);
    }
    Ok((parts, rest))
}

/// The greedy steps for a fraction below one: the next denominator is the one just large enough.
fn greedy(above: Integer, below: Integer, parts: &mut Vec<Integer>, limits: &Limits) -> Result<()> {
    let (mut above, mut below) = (above, below);
    while !above.is_one() {
        limits.check()?;
        let step = below.div_rem(&above)?.0 + 1;
        let left = &above * &step - &below;
        let whole = Fraction::new(left, below * step.clone())?;
        parts.push(step);
        (above, below) = (whole.numerator().clone(), whole.denominator().clone());
        if above.is_zero() {
            return Ok(());
        }
    }
    parts.push(below);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The terms of a rational number give it back, and so do the convergents.
    #[test]
    fn rationals_and_their_convergents() {
        let none = Limits::none();
        for above in -20i64..20 {
            for below in 1i64..20 {
                let x = Fraction::new(above, below).unwrap();
                let terms = of_fraction(&x, &none).unwrap();
                assert!(terms.iter().skip(1).all(|t| *t > Integer::ZERO), "{x}");
                assert_eq!(convergents(&terms, &none).unwrap().last(), Some(&x), "{x}");
            }
        }
    }

    /// The continued fraction of (p + sqrt(d)) / q as plain numbers.
    fn number(p: i64, q: i64, d: i64) -> Result<(Vec<i64>, Vec<i64>)> {
        let found = continued_fraction(
            &Integer::from(p),
            &Integer::from(q),
            &Integer::from(d),
            &Limits::none(),
        )?;
        let values =
            |x: &[Integer]| -> Vec<i64> { x.iter().map(|t| t.to_i64().unwrap()).collect() };
        Ok((values(&found.0), values(&found.1)))
    }

    /// Square roots, whose periods are known.
    #[test]
    fn roots_of_small_numbers() {
        let known: [(i64, &[i64], &[i64]); 5] = [
            (2, &[1], &[2]),
            (3, &[1], &[1, 2]),
            (7, &[2], &[1, 1, 1, 4]),
            (13, &[3], &[1, 1, 1, 1, 6]),
            (16, &[4], &[]),
        ];
        for (d, first, period) in known {
            let found = number(0, 1, d).unwrap();
            assert_eq!(found, (first.to_vec(), period.to_vec()), "sqrt {d}");
        }
    }

    /// p, q and d of (p + sqrt(d)) / q, the terms before the period, and the period.
    type Known = (i64, i64, i64, &'static [i64], &'static [i64]);

    /// The golden ratio, numbers below zero, and numbers with a negative number below the line.
    #[test]
    fn edges_of_continued_fractions() {
        let known: [Known; 6] = [
            (1, 2, 5, &[], &[1]),
            (-1, 2, 5, &[0], &[1]),
            // (1 - sqrt(5)) / 2 is below zero, and has the terms -1, 2 and then 1 for ever.
            (-1, -2, 5, &[-1, 2], &[1]),
            (-3, 2, 7, &[-1], &[1, 4, 1, 1]),
            (1, -3, 2, &[-1, 5], &[8, 4]),
            (5, -7, 11, &[-2, 1, 4], &[3, 6]),
        ];
        for (p, q, d, first, period) in known {
            let found = number(p, q, d).unwrap();
            assert_eq!(found, (first.to_vec(), period.to_vec()), "({p} + sqrt {d}) / {q}");
        }
        assert!(number(0, 0, 5).is_err() && number(1, 2, -5).is_err());
    }

    /// Every Egyptian fraction adds up to the number it came from, with different denominators.
    #[test]
    fn egyptian_fractions_add_up() {
        let none = Limits::none();
        for above in 1i64..12 {
            for below in above..12 {
                check_parts(above, below);
            }
        }
        // A number above one begins with 1 + 1/2 + 1/3 and so on, and the denominators of that sum
        // grow as fast as its length, so only small ones are quick.
        for (above, below) in [(3, 2), (2, 1), (7, 3), (3, 1), (9, 2)] {
            check_parts(above, below);
        }
        assert!(egyptian_fraction(&Fraction::from(0), &none).is_err());
        assert!(egyptian_fraction(&Fraction::new(-1, 2).unwrap(), &none).is_err());
    }

    /// The unit fractions of one number add up to it, and no denominator comes twice.
    fn check_parts(above: i64, below: i64) {
        let x = Fraction::new(above, below).unwrap();
        let parts = egyptian_fraction(&x, &Limits::none()).unwrap();
        let sum = parts.iter().try_fold(Fraction::from(0), |sum, part| {
            Ok::<Fraction, Error>(&sum + &Fraction::new(Integer::ONE, part.clone())?)
        });
        assert_eq!(sum.unwrap(), x, "{x} gave {parts:?}");
        assert!(parts.windows(2).all(|pair| pair[0] != pair[1]), "{x}");
    }
}
