//! Which products of the factors modulo p^a are factors over the integers (Zassenhaus, "On Hensel
//! factorization I", 1969).
//!
//! The sets of factors are tried by size, smallest first, so a factor found has no factors of its own,
//! and what is left at the end has none either. The sums of the roots of a factor and of their squares
//! are small, while those of a random set are random numbers modulo P. That test needs only two sums of
//! words for each set (Abbott, Shoup and Zimmermann, "Factorization in Z[x]: the searching phase",
//! 2000). The squares are there for polynomials in x^2, whose factors modulo p often have no term in
//! x^(d - 1).

use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{Integers, LongResiduesModN, Ring, ZZ};

/// How many sets of factors are tried at most. Without lattices for the knapsack method, which needs
/// far fewer, polynomials with more factors modulo every prime are refused.
const MOST_SETS: u64 = 1 << 24;

/// What the search keeps.
struct Search<'a> {
    ring: PolyRing<Integers>,
    /// The part of the polynomial whose factors are not known yet.
    rest: Poly<Integers>,
    /// The factors modulo P that are left, with 1 as their highest coefficient.
    local: Vec<Vec<Integer>>,
    modulus: &'a Integer,
    /// For each factor, c s_1 and c^2 s_2 for the highest coefficient c of the rest and the sums s_k of
    /// the k-th powers of the roots of the factor, modulo P, as fractions of P in units of 2^-64.
    traces: Vec<[u64; 2]>,
    /// How far from 0 such sums for a true factor can be, in the same units, if the test is of use.
    widths: [Option<u64>; 2],
    degrees: &'a [bool],
    found: Vec<Poly<Integers>>,
    tried: u64,
}

/// The factors over the integers of f, which has no square factors, no common factor of its
/// coefficients and a highest coefficient above zero, from its factors modulo P: their product is f
/// divided by its highest coefficient. P is above twice any coefficient of a factor of f times the
/// highest coefficient of the cofactor.
pub(crate) fn recombine(
    f: Poly<Integers>,
    local: Vec<Vec<Integer>>,
    modulus: &Integer,
    degrees: &[bool],
    limits: &Limits,
) -> Result<Vec<Poly<Integers>>> {
    let (ring, widths) = (PolyRing::new(ZZ, "x"), widths(&f, modulus));
    let (traces, found) = (Vec::new(), Vec::new());
    let mut search =
        Search { ring, rest: f, local, modulus, traces, widths, degrees, found, tried: 0 };
    search.measure();
    let mut size = 1;
    while 2 * size <= search.local.len() {
        if !search.try_size(size, limits)? {
            size += 1;
        }
    }
    let Search { mut found, rest, .. } = search;
    if rest.len() > 1 {
        found.push(rest);
    }
    Ok(found)
}

/// The length of f, rounded up: the root of the sum of the squares of its coefficients.
pub(crate) fn norm(f: &[Integer], limits: &Limits) -> Result<Integer> {
    let (root, rest) = ZZ.dot(f, f).sqrt_rem(limits)?;
    Ok(if rest.is_zero() { root } else { root + 1 })
}

/// How far from 0 the sums of a true factor can be, as fractions of P in units of 2^-64. For a factor g
/// of degree d, c^k s_k(g) is an integer of at most d (c r)^k in size, where r bounds the roots of f.
fn widths(f: &[Integer], modulus: &Integer) -> [Option<u64>; 2] {
    let bits = root_bits(f);
    [1, 2].map(|k| {
        let bound = &Integer::from(f.len() - 1) << (k * bits + 64);
        let (scaled, _) = bound.div_rem(modulus).unwrap_or_default();
        (scaled + 1).to_u64().filter(|w| *w < 1 << 62)
    })
}

/// A number of bits b with |c r| below 2^b for the highest coefficient c and every root r of f. Each
/// root is at most 2 max |f_(n-i) / c|^(1/i) in size (Fujiwara, "Über die obere Schranke des absoluten
/// Betrages der Wurzeln einer algebraischen Gleichung", 1916), and |x| is below 2^bits(x).
fn root_bits(f: &[Integer]) -> usize {
    let n = f.len() - 1;
    let top = f[n].bits();
    let each = (1..=n).filter(|&i| !f[n - i].is_zero());
    1 + each.map(|i| (f[n - i].bits() + (i - 1) * top).div_ceil(i)).max().unwrap_or(0)
}

/// c s_1 and c^2 s_2 for a factor x^d + a x^(d-1) + b x^(d-2) + ..., which are -c a and c^2 (a^2 - 2 b),
/// as above.
fn power_sums(g: &[Integer], c: &Integer, modulus: &Integer) -> [u64; 2] {
    let d = g.len() - 1;
    let a = &g[d - 1];
    let b = if d >= 2 { g[d - 2].clone() } else { Integer::ZERO };
    let second = &(c * c) * &(a * a - b * 2);
    [-(c * a), second].map(|x| {
        let (_, low) = x.div_rem(modulus).unwrap_or_default();
        let (scaled, _) = (&low << 64).div_rem(modulus).unwrap_or_default();
        scaled.to_u64().unwrap_or(0)
    })
}

impl Search<'_> {
    /// The sums for the highest coefficient of the rest.
    fn measure(&mut self) {
        let top = &self.rest[self.rest.len() - 1];
        self.traces = self.local.iter().map(|g| power_sums(g, top, self.modulus)).collect();
    }

    /// Tries all sets of this size, and tells whether one was a factor. A set of half of the factors
    /// has to contain the first one, since otherwise the rest would be tried too.
    fn try_size(&mut self, size: usize, limits: &Limits) -> Result<bool> {
        let count = self.local.len();
        let mut chosen: Vec<usize> = (0..size).collect();
        loop {
            self.tried += 1;
            if self.tried.is_multiple_of(4096) {
                limits.check()?;
            }
            if self.tried > MOST_SETS {
                return Err(too_many(count));
            }
            if self.passes(&chosen) && self.take(&chosen, limits)? {
                return Ok(true);
            }
            if !next_set(&mut chosen, count) || (2 * size == count && chosen[0] > 0) {
                return Ok(false);
            }
        }
    }

    /// Whether the degree of the product is possible, and its sums are small enough.
    fn passes(&self, chosen: &[usize]) -> bool {
        let degree: usize = chosen.iter().map(|&i| self.local[i].len() - 1).sum();
        let is_small = |k: usize| {
            let Some(width) = self.widths[k] else { return true };
            let sum = chosen.iter().fold(0u64, |sum, &i| sum.wrapping_add(self.traces[i][k]));
            // Each part of the sum was rounded down by less than 1.
            let slack = width + chosen.len() as u64;
            sum.wrapping_add(slack) <= 2 * slack
        };
        self.degrees[degree] && is_small(0) && is_small(1)
    }

    /// Takes the product of the chosen factors out of the rest if it divides it.
    fn take(&mut self, chosen: &[usize], limits: &Limits) -> Result<bool> {
        let residues = PolyRing::new(LongResiduesModN::new(self.modulus.clone())?, "x");
        if !self.constant_divides(&residues, chosen) {
            return Ok(false);
        }
        let mut product = vec![residues.base().integer(&self.rest[self.rest.len() - 1])];
        for &i in chosen {
            product = residues.multiply(&product, &self.local[i], limits)?;
        }
        let product: Vec<_> = product.into_iter().map(|c| self.symmetric(c)).collect();
        let (_, factor) = self.ring.primitive_part(&product);
        if self.rest[0].checked_quotient(&factor[0]).is_none() {
            return Ok(false);
        }
        let quotient = match self.ring.divide_exactly(&self.rest, &factor, limits) {
            Err(Error::NotInvertible(_)) => return Ok(false),
            other => other?,
        };
        self.rest = quotient;
        self.found.push(factor);
        let local = std::mem::take(&mut self.local).into_iter().enumerate();
        self.local = local.filter(|(i, _)| !chosen.contains(i)).map(|(_, g)| g).collect();
        self.measure();
        Ok(true)
    }
}

impl Search<'_> {
    /// The number from -P/2 to P/2 that a residue stands for.
    fn symmetric(&self, c: Integer) -> Integer {
        if c > (self.modulus >> 1) { c - self.modulus } else { c }
    }

    /// Whether the constant term of c times the product divides c f(0), as it does for a factor. It
    /// costs far less than the product.
    fn constant_divides(&self, residues: &PolyRing<LongResiduesModN>, chosen: &[usize]) -> bool {
        let (base, top) = (residues.base(), &self.rest[self.rest.len() - 1]);
        let low =
            chosen.iter().fold(base.integer(top), |low, &i| base.mul(&low, &self.local[i][0]));
        let low = self.symmetric(low);
        !low.is_zero() && (top * &self.rest[0]).checked_quotient(&low).is_some()
    }
}

/// The next set of the same size in the order of the dictionary, if there is one.
fn next_set(chosen: &mut [usize], count: usize) -> bool {
    let size = chosen.len();
    let Some(i) = (0..size).rev().find(|&i| chosen[i] < count - size + i) else {
        return false;
    };
    chosen[i] += 1;
    for j in i + 1..size {
        chosen[j] = chosen[j - 1] + 1;
    }
    true
}

fn too_many(count: usize) -> Error {
    Error::unsupported(format!(
        "factoring a polynomial with {count} factors modulo every prime tried; this needs the \
         knapsack method of van Hoeij with lattice reduction"
    ))
}
