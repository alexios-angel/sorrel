//! Relations y^2 = A g(x) modulo n, where A g(x) is a product of primes of the base.
//!
//! A candidate of the sieve is divided by the primes that can divide it: a prime p of the base
//! divides g(x) only at the two positions where the sieve counted it, so one remainder decides it.
//! What is left over is coprime to the whole base. If it is one, the relation is complete. If it is
//! below the square of the largest prime of the base, it is a prime of its own, and two candidates
//! with the same one give a relation together (the single large prime variation).

use super::base::Base;
use super::poly::{Family, NONE, Poly};
use sorrel_base::Result;
use sorrel_int::Integer;
use sorrel_word::Modulus;

/// How much larger than the largest prime of the base a leftover prime may be. FLINT's quadratic
/// sieve takes 60 times; above about 2^12 primes the square of the largest prime is the lower bound
/// of the two anyway.
const LARGE: u64 = 64;

/// A relation: y, and the primes of A g(x) by their place in the base.
pub(super) struct Relation {
    pub(super) y: Integer,
    pub(super) factors: Vec<(u32, u32)>,
    /// A large prime that divides A g(x) twice, from two candidates joined, or one.
    pub(super) extra: u64,
    is_negative: bool,
}

/// What a candidate of the sieve turned out to be.
pub(super) enum Candidate {
    /// Every prime of A g(x) is in the base.
    Complete(Relation),
    /// One prime is missing, and it is this one.
    Partial(u64, Relation),
    /// The value is not smooth enough to use.
    Rough,
}

/// Divides A g(x) at the position `at` of the interval, which begins at x = -M, by the base.
pub(super) fn evaluate(
    base: &Base,
    family: &Family,
    poly: &Poly,
    at: u32,
    half: u32,
) -> Result<Candidate> {
    let x = i64::from(at) - i64::from(half);
    let value = (&family.a * x + (&poly.b << 1)) * x + &poly.c;
    let mut relation = Relation {
        y: &family.a * x + &poly.b,
        factors: Vec::new(),
        extra: 1,
        is_negative: value.is_negative(),
    };
    let mut value = value.abs();
    relation.push(0, value.trailing_zeros() as u32);
    value = &value >> value.trailing_zeros();
    // The primes of A divide A g(x) once more often than they divide g(x).
    for &place in &family.places {
        let exponent = remove(&mut value, u64::from(base.primes[place]))?;
        relation.push(place, exponent + 1);
    }
    // The primes of the multiplier are not sieved either, because they have one root only.
    for &place in &base.multiplier_places {
        let exponent = remove(&mut value, u64::from(base.primes[place]))?;
        relation.push(place, exponent);
    }
    divide_by_base(base, poly, at, &mut relation, &mut value)?;
    Ok(classify(relation, &value, base))
}

/// Divides by every sieved prime whose position says that it divides.
fn divide_by_base(
    base: &Base,
    poly: &Poly,
    at: u32,
    relation: &mut Relation,
    value: &mut Integer,
) -> Result<()> {
    for (i, &roots) in poly.roots.iter().enumerate().skip(1) {
        if value.is_one() {
            return Ok(());
        }
        if roots != NONE && [roots[0], roots[1]].contains(&base.remainder(i, at)) {
            let exponent = remove(value, u64::from(base.primes[i]))?;
            relation.push(i, exponent);
        }
    }
    Ok(())
}

/// Which relation a left-over value makes.
fn classify(relation: Relation, value: &Integer, base: &Base) -> Candidate {
    if value.is_one() {
        return Candidate::Complete(relation);
    }
    let largest = u64::from(*base.primes.last().unwrap_or(&2));
    // What is left has no prime factor in the base, so below the square of the largest prime of the
    // base it is a prime itself, and the sieve may use it as if it belonged to the base.
    let bound = largest.saturating_mul(largest).min(largest.saturating_mul(LARGE));
    match value.to_u64().filter(|&left| left < bound) {
        Some(left) => Candidate::Partial(left, relation),
        None => Candidate::Rough,
    }
}

impl Relation {
    /// Counts a prime of the base, if it divides at all.
    fn push(&mut self, place: usize, exponent: u32) {
        if exponent > 0 {
            self.factors.push((place as u32, exponent));
        }
    }

    /// The relation of two candidates that share their large prime: the product of both, in which
    /// that prime appears squared and so belongs to the square root.
    pub(super) fn combine(&self, other: &Relation, large: u64, n: &Integer) -> Result<Relation> {
        let mut factors = [&self.factors[..], &other.factors[..]].concat();
        factors.sort_unstable();
        factors.dedup_by(|later, kept| {
            later.0 == kept.0 && {
                kept.1 += later.1;
                true
            }
        });
        Ok(Relation {
            y: (&self.y * &other.y).div_rem(n)?.1,
            factors,
            extra: large,
            is_negative: self.is_negative != other.is_negative,
        })
    }

    /// The rows of the matrix that this relation fills: the primes with an odd exponent, and the
    /// row of the sign for a negative value.
    pub(super) fn odd_places(&self, sign: usize) -> impl Iterator<Item = usize> + '_ {
        let odd = self.factors.iter().filter(|&&(_, e)| e % 2 == 1);
        odd.map(|&(place, _)| place as usize).chain(self.is_negative.then_some(sign))
    }
}

/// Divides out every power of a prime, and gives how often it divided.
fn remove(value: &mut Integer, p: u64) -> Result<u32> {
    let modulus = Modulus::new(p)?;
    let divisor = Integer::from(p);
    let mut exponent = 0;
    while value.modulo_word(&modulus) == 0 {
        *value = value.exact_quotient(&divisor);
        exponent += 1;
    }
    Ok(exponent)
}
