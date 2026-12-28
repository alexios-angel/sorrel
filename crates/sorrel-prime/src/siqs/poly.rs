//! The polynomials g(x) = A x^2 + 2 B x + C, many for each A (Contini, "Factoring integers with
//! the self-initializing quadratic sieve", 1997).
//!
//! A is a product q_1 ... q_s of primes of the base near the size sqrt(2 k n) / M, so that g stays
//! below M sqrt(k n / 2) on the sieve interval -M <= x < M. For B = ±B_1 ± ... ± B_s with
//! B_l = (A / q_l) γ_l and γ_l^2 (A / q_l)^2 = k n modulo q_l, B^2 = k n modulo A, and
//! (A x + B)^2 - k n = A g(x). The 2^(s - 1) choices of the signs follow each other in Gray's code,
//! where one sign changes at a time, and so the roots of g modulo each prime move by 2 B_l / A.

use super::base::Base;
use sorrel_base::{Error, Random, Result};
use sorrel_int::Integer;
use sorrel_word::Modulus;
use std::collections::HashSet;

/// The positions of a prime that is not sieved: those of A, of k, and 2.
pub(super) const NONE: [u32; 2] = [u32::MAX; 2];

/// Among how many primes of a size the one of A is picked. More of them make the A values
/// different from each other, fewer keep them closer to the best size.
const WINDOW: usize = 12;

/// One A, its terms B_l, and the steps of the roots modulo each prime of the base.
pub(super) struct Family {
    pub(super) a: Integer,
    /// The places in the base of the primes of A.
    pub(super) places: Vec<usize>,
    terms: Vec<Integer>,
    /// steps[l * size + i] = 2 B_l / A modulo the i-th prime.
    steps: Vec<u32>,
}

/// The current polynomial, and where each prime divides it: positions i = x + M in the sieve,
/// modulo the prime.
pub(super) struct Poly {
    pub(super) b: Integer,
    pub(super) c: Integer,
    pub(super) roots: Vec<[u32; 2]>,
    /// Bit l is set when B_l comes with a minus.
    signs: u64,
    index: u64,
}

/// How A is chosen: its size, how many primes it has, and which primes of the base it may use.
pub(super) struct Shape {
    /// The base-2 logarithm of sqrt(2 k n) / M.
    target: f64,
    count: usize,
    pool: Vec<usize>,
}

impl Shape {
    /// The primes of A are near target^(1 / s), at most a quarter of the largest prime and 2^12.
    /// Primes below `first` are not sieved, and the primes of k have one root only, so neither is
    /// taken.
    pub(super) fn new(base: &Base, half: u32, first: usize) -> Result<Shape> {
        let target = (base.kn.bits() as f64 + 1.0) / 2.0 - f64::from(half).log2();
        let largest = f64::from(*base.primes.last().unwrap_or(&2));
        let cap = (largest / 4.0).clamp(128.0, 4096.0).log2();
        let count = ((target / cap).ceil() as usize).max(2);
        let ideal = target / count as f64;
        let fits =
            |i: &usize, width: f64| (f64::from(base.primes[*i]).log2() - ideal).abs() <= width;
        let usable: Vec<usize> =
            (first.max(1)..base.primes.len()).filter(|&i| base.roots[i] != 0).collect();
        let mut pool: Vec<usize> = usable.iter().copied().filter(|i| fits(i, 1.0)).collect();
        if pool.len() < 2 * count + 4 {
            pool = usable;
        }
        if pool.len() < count + 2 {
            return Err(Error::unsupported("a sieve with so few primes"));
        }
        Ok(Shape { target, count, pool })
    }
}

impl Family {
    /// A new A, which was not used before.
    pub(super) fn new(
        base: &Base,
        shape: &Shape,
        random: &mut Random,
        used: &mut HashSet<Vec<usize>>,
    ) -> Result<Family> {
        for _ in 0..1000 {
            let places = choose(base, shape, random);
            if places.len() == shape.count && used.insert(places.clone()) {
                return Family::with_places(base, places);
            }
        }
        Err(Error::unsupported("a sieve that needs so many polynomials"))
    }

    fn with_places(base: &Base, places: Vec<usize>) -> Result<Family> {
        let a: Integer = places.iter().map(|&i| Integer::from(u64::from(base.primes[i]))).product();
        let mut terms = Vec::new();
        for &i in &places {
            terms.push(term(base, &a, i)?);
        }
        let steps = all_steps(base, &a, &terms)?;
        Ok(Family { a, places, terms, steps })
    }

    /// The first polynomial, with all signs plus.
    pub(super) fn first(&self, base: &Base, half: u32) -> Result<Poly> {
        let b: Integer = self.terms.iter().cloned().sum();
        let c = self.c(base, &b)?;
        let mut roots = vec![NONE; base.primes.len()];
        for (i, roots) in roots.iter_mut().enumerate().skip(1) {
            if base.roots[i] != 0 && !self.places.contains(&i) {
                *roots = self.roots(base, i, &b, half)?;
            }
        }
        Ok(Poly { b, c, roots, signs: 0, index: 0 })
    }

    /// C = (B^2 - k n) / A, which is exact.
    fn c(&self, base: &Base, b: &Integer) -> Result<Integer> {
        let rest = b * b - &base.kn;
        rest.checked_quotient(&self.a).ok_or(Error::invalid("B^2 = k n modulo A"))
    }

    /// The positions x + M of the roots x = (±t - B) / A of g modulo the i-th prime.
    fn roots(&self, base: &Base, i: usize, b: &Integer, half: u32) -> Result<[u32; 2]> {
        let p = Modulus::new(u64::from(base.primes[i]))?;
        let inverse = p.inverse(self.a.modulo_word(&p))?;
        let (t, b, m) = (u64::from(base.roots[i]), b.modulo_word(&p), p.reduce(u64::from(half)));
        let at = |sign_t: u64| p.add(p.mul(inverse, p.sub(sign_t, b)), m) as u32;
        Ok([at(t), at(p.negate(t))])
    }

    /// Whether the family has another polynomial after this one.
    pub(super) fn has_more(&self, poly: &Poly) -> bool {
        poly.index + 1 < 1 << (self.places.len() - 1)
    }

    /// Goes on to the next polynomial of the family.
    pub(super) fn next(&self, base: &Base, poly: &mut Poly) -> Result<()> {
        let index = poly.index + 1;
        let l = index.trailing_zeros() as usize;
        let is_minus = poly.signs >> l & 1 == 0;
        let twice = &self.terms[l] << 1;
        poly.b = if is_minus { &poly.b - &twice } else { &poly.b + &twice };
        (poly.signs, poly.index) = (poly.signs ^ 1 << l, index);
        poly.c = self.c(base, &poly.b)?;
        let steps = &self.steps[l * base.primes.len()..(l + 1) * base.primes.len()];
        for ((roots, &step), &p) in poly.roots.iter_mut().zip(steps).zip(&base.primes) {
            if *roots != NONE {
                // B goes down by 2 B_l, so the roots go up by 2 B_l / A, or the other way.
                roots.iter_mut().for_each(|r| *r = shift(*r, step, p, is_minus));
            }
        }
        Ok(())
    }
}

/// One B_l: it is zero modulo every prime of A but q_l, and a root of k n modulo that one.
fn term(base: &Base, a: &Integer, place: usize) -> Result<Integer> {
    let q = Modulus::new(u64::from(base.primes[place]))?;
    let rest = a.checked_quotient(&Integer::from(q.value()));
    let rest = rest.ok_or(Error::invalid("a prime of A twice"))?;
    let gamma = q.mul(u64::from(base.roots[place]), q.inverse(rest.modulo_word(&q))?);
    // Of the two roots the smaller one keeps B small, which keeps the values of g small.
    Ok(rest * gamma.min(q.value() - gamma) as i64)
}

/// How far the roots of g move when the sign of one B_l changes: 2 B_l / A modulo each prime.
fn all_steps(base: &Base, a: &Integer, terms: &[Integer]) -> Result<Vec<u32>> {
    let size = base.primes.len();
    let mut steps = vec![0; terms.len() * size];
    for i in 1..size {
        let p = Modulus::new(u64::from(base.primes[i]))?;
        let Ok(inverse) = p.inverse(a.modulo_word(&p)) else { continue };
        for (l, term) in terms.iter().enumerate() {
            let twice = p.add(term.modulo_word(&p), term.modulo_word(&p));
            steps[l * size + i] = p.mul(twice, inverse) as u32;
        }
    }
    Ok(steps)
}

/// r + step or r - step modulo p.
fn shift(r: u32, step: u32, p: u32, is_up: bool) -> u32 {
    match is_up {
        true if r + step >= p => r + step - p,
        true => r + step,
        false if r >= step => r - step,
        false => r + p - step,
    }
}

/// The places of the primes of a new A: each one is chosen at random among those nearest to the
/// size that brings the product to the target, so that A stays within a few percent of it. An A
/// that is too large makes the values of g larger, and smooth ones rarer.
fn choose(base: &Base, shape: &Shape, random: &mut Random) -> Vec<usize> {
    let mut places: Vec<usize> = Vec::new();
    let mut need = shape.target;
    for _ in 0..16 * shape.count {
        let left = (shape.count - places.len()) as f64;
        let place = near(base, shape, random, need / left);
        if !places.contains(&place) {
            need -= f64::from(base.primes[place]).log2();
            places.push(place);
        }
        if places.len() == shape.count {
            break;
        }
    }
    places.sort_unstable();
    places
}

/// A place of the pool whose prime is near 2^bits, at random among the nearest few.
fn near(base: &Base, shape: &Shape, random: &mut Random, bits: f64) -> usize {
    let wanted = bits.exp2();
    let found = shape.pool.partition_point(|&i| f64::from(base.primes[i]) < wanted);
    let window = WINDOW.min(shape.pool.len());
    let first = found.saturating_sub(window / 2).min(shape.pool.len() - window);
    shape.pool[first + random.below(window)]
}

#[cfg(test)]
mod tests {
    use super::super::base::Found;
    use super::*;
    use sorrel_base::Limits;

    const HALF: u32 = 8192;

    /// Each prime divides the values of a polynomial where the sieve looks for it.
    fn check_roots(base: &Base, family: &Family, poly: &Poly) {
        for (&p, roots) in base.primes.iter().zip(&poly.roots) {
            for &root in roots.iter().filter(|&&root| root != u32::MAX) {
                let x = Integer::from(i64::from(root) - i64::from(HALF));
                let value = (&family.a * &x + &poly.b * 2) * &x + &poly.c;
                assert!(root < p && value.checked_quotient(&u64::from(p).into()).is_some(), "{p}");
            }
        }
    }

    /// All polynomials of a family have the right roots, and no two have the same B or opposite
    /// ones, which would give the same values again.
    #[test]
    fn polynomials_of_a_family() {
        let n = Integer::from(1_000_000_000_000_037u64) * 1_000_000_000_000_091;
        let Found::Base(base) = Base::build(&n, 250, &Limits::none()).unwrap() else {
            panic!("a small factor of {n}")
        };
        let shape = Shape::new(&base, HALF, 7).unwrap();
        let family = Family::new(&base, &shape, &mut Random::new(1), &mut HashSet::new()).unwrap();
        let mut poly = family.first(&base, HALF).unwrap();
        let mut seen = HashSet::from([poly.b.abs()]);
        check_roots(&base, &family, &poly);
        while family.has_more(&poly) {
            family.next(&base, &mut poly).unwrap();
            check_roots(&base, &family, &poly);
            assert!(seen.insert(poly.b.abs()), "{} comes twice", poly.b);
        }
        assert_eq!(seen.len(), 1 << (shape.count - 1));
    }
}
