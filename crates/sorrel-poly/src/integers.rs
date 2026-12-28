//! Common divisors and resultants over the integers and the fractions, computed modulo several primes of
//! one word (Brown, "On Euclid's algorithm and the computation of polynomial greatest common
//! divisors", Journal of the ACM 18, 1971).

use crate::basic::{modulo, squares};
use crate::gcd::{Coefficients, field_extended_gcd, field_gcd, field_resultant};
use crate::ring::PolyRing;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::{
    Integers, PrimeField, Rationals, Remainders, Ring, ZZ, common_denominator, word_primes,
};

/// The error if there were no more primes, which can't happen: there are more than 10^17 of them.
fn no_more_primes() -> Error {
    Error::unsupported("numbers that need more primes than one word has")
}

impl Coefficients for Integers {
    fn gcd_polys(&self, a: &[Integer], b: &[Integer], limits: &Limits) -> Result<Vec<Integer>> {
        let ring = PolyRing::new(ZZ, "x");
        let ((content_a, a), (content_b, b)) = (ring.primitive_part(a), ring.primitive_part(b));
        let content = content_a.gcd(&content_b);
        let common = match (a.is_empty(), b.is_empty()) {
            (true, _) => b,
            (_, true) => a,
            _ => primitive_gcd(&ring, &a, &b, limits)?,
        };
        Ok(ring.scaled(&common, &content))
    }

    fn resultant_polys(&self, a: &[Integer], b: &[Integer], limits: &Limits) -> Result<Integer> {
        let (Some(top_a), Some(top_b)) = (a.last(), b.last()) else { return Ok(Integer::ZERO) };
        // Hadamard's bound for the determinant of Sylvester's matrix, squared.
        let power = |x: Integer, n: usize| x.power_within(n as u64, limits);
        let bound = power(squares(a), b.len() - 1)? * power(squares(b), a.len() - 1)?;
        let mut known = Remainders::new(1);
        for field in word_primes() {
            // The modulus has to be above twice the size of the answer.
            if 2 * known.modulus().bits() > bound.bits() + 4 {
                return Ok(known.numbers().swap_remove(0));
            }
            // A prime that divides the highest coefficients changes the resultant.
            if field.integer(top_a) != 0 && field.integer(top_b) != 0 {
                let (a, b) = (modulo(&field, a), modulo(&field, b));
                known.add(&field, &[field_resultant(&field, &a, &b, limits)?]);
            }
        }
        Err(no_more_primes())
    }
}

/// The greatest common divisor of two polynomials whose coefficients have no common factor.
///
/// Modulo a prime the degree can only be too high, and that rarely. A candidate of the lowest degree
/// seen that divides both polynomials is the answer.
fn primitive_gcd(
    ring: &PolyRing<Integers>,
    a: &[Integer],
    b: &[Integer],
    limits: &Limits,
) -> Result<Vec<Integer>> {
    let top = a[a.len() - 1].gcd(&b[b.len() - 1]);
    let mut known = Remainders::new(a.len().min(b.len()));
    for field in word_primes() {
        limits.check()?;
        let factor = field.integer(&top);
        if factor == 0 {
            continue;
        }
        let mut image = field_gcd(&field, &modulo(&field, a), &modulo(&field, b), limits)?;
        if image.len() == 1 {
            return Ok(ring.one());
        }
        if image.len() < known.count() {
            // All primes before had a degree that was too high.
            known = Remainders::new(image.len());
        }
        if image.len() > known.count() {
            continue;
        }
        // The highest coefficient of the answer is a divisor of `top`, so scale it to that.
        field.scale(&mut image, &factor);
        let has_changed = known.add(&field, &image);
        if let Some(common) = candidate(ring, &known, has_changed)
            && divides(ring, &common, a, limits)
            && divides(ring, &common, b, limits)
        {
            return Ok(common);
        }
    }
    Err(no_more_primes())
}

/// What the common divisor is if enough primes are known, unless it is clear that they are too few.
fn candidate(
    ring: &PolyRing<Integers>,
    known: &Remainders,
    has_changed: bool,
) -> Option<Vec<Integer>> {
    let numbers = known.numbers();
    // Numbers that look random have about the size of the modulus. Smaller ones may be right.
    let is_small = numbers.iter().all(|x| x.bits() + 12 < known.modulus().bits());
    (is_small || !has_changed).then(|| ring.primitive_part(&numbers).1)
}

fn divides(ring: &PolyRing<Integers>, a: &[Integer], b: &[Integer], limits: &Limits) -> bool {
    ring.divide_exactly(b, a, limits).is_ok()
}

/// `[s, t, [r]]` with `s * a + t * b = r`, a number that isn't zero, for two polynomials without a common
/// factor. The number is their resultant, so that all of these are integers and none is long.
fn cofactors(a: &[Integer], b: &[Integer], limits: &Limits) -> Result<[Vec<Integer>; 3]> {
    let ring = PolyRing::new(ZZ, "x");
    let (degree_a, degree_b) = (a.len() - 1, b.len() - 1);
    if degree_b == 0 {
        return Ok([ring.zero(), ring.one(), b.to_vec()]);
    }
    if degree_a == 0 {
        return Ok([ring.one(), ring.zero(), a.to_vec()]);
    }
    let mut known = Remainders::new(degree_b + degree_a + 1);
    for field in word_primes() {
        limits.check()?;
        let Some(image) = cofactors_modulo(&field, a, b, limits)? else { continue };
        if known.add(&field, &image) {
            continue;
        }
        let mut s = known.numbers();
        let resultant = s.split_off(degree_b + degree_a);
        let t = ring.trim(s.split_off(degree_b));
        let s = ring.trim(s);
        // The equation itself shows that there were enough primes.
        if ring.add(&ring.multiply(&s, a, limits)?, &ring.multiply(&t, b, limits)?) == resultant {
            return Ok([s, t, resultant]);
        }
    }
    Err(no_more_primes())
}

/// The coefficients of s, those of t and the resultant modulo a prime. There is no answer for the few
/// primes that divide the resultant or a highest coefficient.
fn cofactors_modulo(
    field: &PrimeField,
    a: &[Integer],
    b: &[Integer],
    limits: &Limits,
) -> Result<Option<Vec<u64>>> {
    let (a, b) = (modulo(field, a), modulo(field, b));
    if a.last() == Some(&0) || b.last() == Some(&0) {
        return Ok(None);
    }
    let resultant = field_resultant(field, &a, &b, limits)?;
    if resultant == 0 {
        return Ok(None);
    }
    let [_, mut image, t] = field_extended_gcd(field, &a, &b, limits)?;
    image.resize(b.len() - 1, 0);
    image.extend(t);
    image.resize(b.len() + a.len() - 2, 0);
    field.scale(&mut image, &resultant);
    image.push(resultant);
    Ok(Some(image))
}

impl Coefficients for Rationals {
    fn gcd_polys(&self, a: &[Fraction], b: &[Fraction], limits: &Limits) -> Result<Vec<Fraction>> {
        let (a, b) = (common_denominator(a).0, common_denominator(b).0);
        let common = ZZ.gcd_polys(&a, &b, limits)?;
        let Some(top) = common.last().cloned() else { return Ok(Vec::new()) };
        common.into_iter().map(|c| Fraction::new(c, top.clone())).collect()
    }

    fn resultant_polys(&self, a: &[Fraction], b: &[Fraction], limits: &Limits) -> Result<Fraction> {
        if a.is_empty() || b.is_empty() {
            return Ok(Fraction::ZERO);
        }
        let ((whole_a, below_a), (whole_b, below_b)) =
            (common_denominator(a), common_denominator(b));
        let power = |x: Integer, n: usize| x.power_within(n as u64, limits);
        let below = power(below_a, b.len() - 1)? * power(below_b, a.len() - 1)?;
        Fraction::new(ZZ.resultant_polys(&whole_a, &whole_b, limits)?, below)
    }

    fn extended_gcd_polys(
        &self,
        a: &[Fraction],
        b: &[Fraction],
        limits: &Limits,
    ) -> Result<[Vec<Fraction>; 3]> {
        if a.is_empty() || b.is_empty() {
            return field_extended_gcd(self, a, b, limits);
        }
        let ring = PolyRing::new(ZZ, "x");
        let ((a, below_a), (b, below_b)) = (common_denominator(a), common_denominator(b));
        let common = ZZ.gcd_polys(&a, &b, limits)?;
        let a = ring.divide_exactly(&a, &common, limits)?;
        let b = ring.divide_exactly(&b, &common, limits)?;
        let [s, t, resultant] = cofactors(&a, &b, limits)?;
        // The highest coefficient of the common divisor becomes 1.
        let top = &common[common.len() - 1];
        let below = &resultant[0] * top;
        let over = |list: &[Integer], factor: &Integer, below: &Integer| {
            list.iter().map(|c| Fraction::new(c * factor, below.clone())).collect::<Result<_>>()
        };
        Ok([
            over(&common, &Integer::ONE, top)?,
            over(&s, &below_a, &below)?,
            over(&t, &below_b, &below)?,
        ])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Random;
    use sorrel_ring::QQ;

    /// A polynomial with small fractions as coefficients.
    fn fractions(random: &mut Random, count: usize) -> Vec<Fraction> {
        let mut entry = || {
            let above = Integer::from(random.below(19) as i64 - 9);
            Fraction::new(above, Integer::from(random.below(5) + 1)).unwrap()
        };
        let list = (0..count).map(|_| entry()).collect();
        PolyRing::new(QQ, "x").trim(list)
    }

    #[test]
    fn cofactors_are_those_of_euclid() {
        let (ring, none) = (PolyRing::new(QQ, "x"), Limits::none());
        let mut random = Random::new(1);
        for round in 0..200 {
            let [a, b, c] = [1, 7, 60].map(|n| fractions(&mut random, round / n % 8 % 5));
            for (a, b) in [(ring.mul(&a, &c), ring.mul(&b, &c)), (a, b)] {
                let answer = QQ.extended_gcd_polys(&a, &b, &none).unwrap();
                assert_eq!(answer, field_extended_gcd(&QQ, &a, &b, &none).unwrap(), "{a:?} {b:?}");
            }
        }
    }
}
