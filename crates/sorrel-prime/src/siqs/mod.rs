//! The self-initialising quadratic sieve, which finds a factor of a number that trial division and
//! the methods for small factors could not split.
//!
//! The sieve looks for values of g(x) = A x^2 + 2 B x + C that are products of small primes. With
//! y = A x + B it is y^2 = A g(x) modulo n, so enough such values give a square on both sides:
//! X^2 = Z^2 modulo n, and then gcd(X - Z, n) is a factor whenever X is not congruent to ±Z. The
//! name comes from Contini, "Factoring integers with the self-initializing quadratic sieve" (1997),
//! where one A serves 2^(s-1) polynomials whose roots follow each other by one step.

mod base;
mod matrix;
mod poly;
mod relation;
mod sieve;

use self::base::{Base, Found};
use self::matrix::Matrix;
use self::poly::{Family, Poly, Shape};
use self::relation::{Candidate, Relation, evaluate};
use self::sieve::{BLOCK, Sieve};
use sorrel_base::{Error, Limits, Random, Result, Room};
use sorrel_int::Integer;
use std::collections::{HashMap, HashSet};

/// How many relations beyond the size of the base are collected. Each one more is a chance of a
/// factor, and the chance that none of 32 works is far below one in a million.
const EXTRA: usize = 32;

/// How many primes the base holds, how wide half the sieve interval is, and how many of the
/// smallest primes are left out of the sieve, by the bits of the number.
///
/// The sizes of the base and the primes left out from 100 to 155 bits are taken from rows of the
/// measured table of FLINT 3.6.0 (`src/qsieve.h`, Copyright (C) 2006, 2011, 2016
/// William Hart, Copyright (C) 2015 Nitin Kumar, LGPL-3.0-or-later). The widths, the smaller rows
/// and the larger ones were chosen here and measured on products of two primes of equal size.
const TUNE: [(usize, usize, u32, usize); 14] = [
    (64, 60, 2048, 4),
    (80, 100, 4096, 5),
    (100, 210, 8192, 6),
    (120, 250, 8192, 7),
    (140, 580, 8192, 8),
    (155, 610, 8192, 8),
    (170, 1200, 16384, 10),
    (185, 2000, 32768, 12),
    (200, 3600, 65536, 14),
    (215, 6000, 65536, 16),
    (230, 10000, 131072, 18),
    (250, 16000, 131072, 20),
    (275, 26000, 262144, 24),
    (300, 40000, 262144, 28),
];

/// A factor of an odd composite number that is no perfect power and has no small prime factor.
pub(crate) fn find_factor(n: &Integer, limits: &Limits) -> Result<Integer> {
    let (size, half, small) = parameters(n.bits())?;
    match Base::build(n, size, limits)? {
        Found::Factor(p) => Ok(Integer::from(p)),
        Found::Base(base) => Work::new(n, base, half, small, limits)?.run(),
    }
}

/// The row of the table for a number of this size.
fn parameters(bits: usize) -> Result<(usize, u32, usize)> {
    match TUNE.iter().find(|row| bits <= row.0) {
        Some(&(_, size, half, small)) => Ok((size, half, small)),
        None => Err(Error::unsupported(format!("factoring a number of {bits} bits"))),
    }
}

/// Everything one run of the sieve needs.
struct Work<'a> {
    n: &'a Integer,
    limits: &'a Limits,
    base: Base,
    shape: Shape,
    sieve: Sieve,
    half: u32,
    small: usize,
    random: Random,
    used: HashSet<Vec<usize>>,
    relations: Vec<Relation>,
    partials: HashMap<u64, Relation>,
    _room: Room,
}

impl<'a> Work<'a> {
    fn new(
        n: &'a Integer,
        base: Base,
        half: u32,
        small: usize,
        limits: &'a Limits,
    ) -> Result<Work<'a>> {
        let shape = Shape::new(&base, half, small)?;
        let sieve = Sieve::new(&base, filling(&base, half, small), limits)?;
        // A relation holds a few hundred bytes, and partial ones are more numerous than full ones.
        let room = limits.room(1024 * (base.primes.len() + EXTRA))?;
        let seed = base.kn.with_digits(|_, digits| digits.first().copied().unwrap_or(1));
        let random = Random::new(seed | 1);
        let (used, relations, partials) = (HashSet::new(), Vec::new(), HashMap::new());
        Ok(Work {
            n,
            limits,
            base,
            shape,
            sieve,
            half,
            small,
            random,
            used,
            relations,
            partials,
            _room: room,
        })
    }

    /// Sieves until the relations give a factor.
    fn run(&mut self) -> Result<Integer> {
        let mut target = self.base.primes.len() + EXTRA;
        loop {
            self.collect(target)?;
            if let Some(factor) = self.solve()? {
                return Ok(factor);
            }
            target += EXTRA;
        }
    }

    /// Takes new polynomials until there are this many relations.
    fn collect(&mut self, target: usize) -> Result<()> {
        while self.relations.len() < target {
            self.limits.check()?;
            let family = Family::new(&self.base, &self.shape, &mut self.random, &mut self.used)?;
            let mut poly = family.first(&self.base, self.half)?;
            while self.relations.len() < target && self.polynomial(&family, &poly)? {
                family.next(&self.base, &mut poly)?;
            }
        }
        Ok(())
    }

    /// Sieves the interval of one polynomial, and says whether the family has more.
    fn polynomial(&mut self, family: &Family, poly: &Poly) -> Result<bool> {
        self.sieve.start(poly);
        let mut start = 0;
        while start < 2 * self.half {
            let width = (2 * self.half - start).min(BLOCK as u32);
            let count = self.sieve.block(&self.base, self.small, start, width);
            for index in 0..count {
                self.take(family, poly, self.sieve.candidate(index))?;
            }
            start += width;
        }
        self.limits.check()?;
        Ok(family.has_more(poly))
    }

    /// Divides one candidate of the sieve and keeps it if it gives a relation.
    fn take(&mut self, family: &Family, poly: &Poly, at: u32) -> Result<()> {
        match evaluate(&self.base, family, poly, at, self.half)? {
            Candidate::Complete(relation) => self.relations.push(relation),
            Candidate::Partial(large, relation) => self.pair(large, relation)?,
            Candidate::Rough => {}
        }
        Ok(())
    }

    /// Keeps a candidate that misses one large prime, or joins it to an earlier one.
    fn pair(&mut self, large: u64, relation: Relation) -> Result<()> {
        match self.partials.get(&large) {
            Some(first) => self.relations.push(first.combine(&relation, large, self.n)?),
            None => drop(self.partials.insert(large, relation)),
        }
        Ok(())
    }

    /// Looks for a factor among the dependencies of the relations.
    fn solve(&mut self) -> Result<Option<Integer>> {
        let sign = self.base.primes.len();
        let mut matrix = Matrix::new(sign + 1, self.relations.len(), self.limits)?;
        for (column, relation) in self.relations.iter().enumerate() {
            relation.odd_places(sign).for_each(|row| matrix.set(row, column));
        }
        let pivots = matrix.reduce(self.limits)?;
        for free in free_columns(&pivots, self.relations.len()) {
            let found = self.square_roots(&matrix.dependency(&pivots, free))?;
            if found.is_some() {
                return Ok(found);
            }
        }
        Ok(None)
    }

    /// The two square roots of one dependency, and the factor that their difference gives. Only a
    /// divisor of n is ever given back, so a wrong factor is impossible.
    fn square_roots(&self, chosen: &[usize]) -> Result<Option<Integer>> {
        let mut exponents = vec![0u64; self.base.primes.len()];
        let (mut x, mut z) = (Integer::ONE, Integer::ONE);
        for &index in chosen {
            let relation = &self.relations[index];
            x = self.reduce(x * &relation.y)?;
            z = self.reduce(z * Integer::from(relation.extra))?;
            relation.factors.iter().for_each(|&(p, e)| exponents[p as usize] += u64::from(e));
        }
        for (place, exponent) in exponents.iter().enumerate().filter(|&(_, &e)| e > 1) {
            let prime = Integer::from(u64::from(self.base.primes[place]));
            z = self
                .reduce(z * prime.power_mod(&Integer::from(exponent / 2), self.n, self.limits)?)?;
        }
        let factor = (x - z).abs().gcd_within(self.n, self.limits)?;
        Ok(Some(factor).filter(|factor| !factor.is_one() && factor != self.n))
    }

    fn reduce(&self, x: Integer) -> Result<Integer> {
        Ok(x.div_rem_within(self.n, self.limits)?.1)
    }
}

/// The columns without a pivot, one for each dependency among the relations.
fn free_columns(pivots: &[usize], columns: usize) -> Vec<usize> {
    let mut is_pivot = vec![false; columns];
    pivots.iter().for_each(|&column| is_pivot[column] = true);
    (0..columns).filter(|&column| !is_pivot[column]).collect()
}

/// The value that the bytes of the sieve start at, so that a byte with its top bit set stands for a
/// value whose known prime factors are large enough to be worth dividing.
///
/// The values of g are below M sqrt(k n / 2). A candidate may miss the logarithms of the primes
/// that are not sieved, and one large prime, which is allowed to be 64 times the largest prime of
/// the base. Three bits more are left over for the rounding of the logarithms.
fn filling(base: &Base, half: u32, small: usize) -> u8 {
    let value = (base.kn.bits() as f64 - 1.0) / 2.0 + f64::from(half).log2() - 0.5;
    let largest = f64::from(*base.primes.last().unwrap_or(&2));
    let missed: f64 = (0..small.max(1))
        .map(|i| f64::from(base.logs[i]) * 2.0 / (f64::from(base.primes[i]) - 1.0))
        .sum();
    let threshold = value - (largest * 64.0).log2() - missed - 3.0;
    128 - (threshold.clamp(8.0, 120.0) as u8)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Products of two primes of the same size, which is the shape that takes the longest.
    #[test]
    fn splits_products_of_two_primes() {
        let none = Limits::none();
        for (a, b) in [(1_000_003u64, 1_000_033u64), (2_147_483_647, 2_147_483_629)] {
            let n = Integer::from(a) * Integer::from(b);
            let factor = find_factor(&n, &none).unwrap();
            assert!(factor == Integer::from(a) || factor == Integer::from(b), "{n}");
        }
    }

    /// The same for numbers of thirty and forty digits, written out.
    #[test]
    fn splits_longer_products() {
        let none = Limits::none();
        let pairs = [
            ("583220705634169", "420388417142753"),
            ("49885278224986867757", "50750541312280087039"),
        ];
        for (a, b) in pairs {
            let (a, b) =
                (Integer::from_text(a, &none).unwrap(), Integer::from_text(b, &none).unwrap());
            let factor = find_factor(&(&a * &b), &none).unwrap();
            assert!(factor == a || factor == b, "{a} {b} gave {factor}");
        }
    }
}
