//! The factor base: a multiplier k, and the primes modulo which k n is a square.

use crate::roots::sqrt_mod_prime;
use crate::sieve::Primes;
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_word::{Modulus, jacobi};

/// The odd multipliers without square factors that are tried. An odd k keeps k n odd.
const MULTIPLIERS: [u32; 27] = [
    1, 3, 5, 7, 11, 13, 15, 17, 19, 21, 23, 29, 31, 33, 35, 37, 39, 41, 43, 47, 51, 53, 55, 57, 59,
    61, 65,
];

/// So many odd primes decide the multiplier.
const SCORED_PRIMES: usize = 300;

/// The primes of the factor base, the square roots of k n modulo them, and their sizes.
pub(super) struct Base {
    pub(super) kn: Integer,
    /// 2 comes first, then the odd primes in their order.
    pub(super) primes: Vec<u32>,
    /// A square root of k n modulo each prime, and 0 for 2 and the primes of k.
    pub(super) roots: Vec<u32>,
    /// The base-2 logarithm of each prime, rounded.
    pub(super) logs: Vec<u8>,
    /// ceil(2^64 / p), for remainders by p with two products (Lemire, Kaser and Kurz, "Faster
    /// remainder by direct computation", 2019).
    pub(super) magic: Vec<u64>,
    /// The places of the odd primes that divide the multiplier, which are not sieved.
    pub(super) multiplier_places: Vec<usize>,
}

/// What building a factor base found: the base, or a prime factor of n among its primes.
pub(super) enum Found {
    Base(Base),
    Factor(u64),
}

impl Base {
    /// The base of `size` primes for an odd n, which is no perfect power. Every prime up to the
    /// largest one is tried as a factor of n on the way.
    pub(super) fn build(n: &Integer, size: usize, limits: &Limits) -> Result<Found> {
        let scored = Primes::new(3, 1 << 32, limits).take(SCORED_PRIMES);
        let k = multiplier(n, &scored.collect::<Result<Vec<u64>>>()?)?;
        let kn = n * i64::from(k);
        let mut base = Base {
            kn,
            primes: vec![2],
            roots: vec![0],
            logs: vec![1],
            magic: vec![0],
            multiplier_places: Vec::new(),
        };
        for p in Primes::new(3, 1 << 32, limits) {
            if base.primes.len() == size {
                break;
            }
            if let Some(factor) = base.add(n, p?)? {
                return Ok(Found::Factor(factor));
            }
        }
        Ok(Found::Base(base))
    }

    /// Adds p if k n is a square modulo p. Gives p back if it divides n.
    fn add(&mut self, n: &Integer, p: u64) -> Result<Option<u64>> {
        let modulus = Modulus::new(p)?;
        if n.modulo_word(&modulus) == 0 {
            return Ok(Some(p));
        }
        let rest = self.kn.modulo_word(&modulus);
        let root = match rest {
            0 => 0,
            _ => match sqrt_mod_prime(rest, &modulus) {
                Some(root) => root,
                None => return Ok(None),
            },
        };
        if root == 0 {
            self.multiplier_places.push(self.primes.len());
        }
        self.primes.push(p as u32);
        self.roots.push(root as u32);
        self.logs.push((p as f64).log2().round() as u8);
        self.magic.push(u64::MAX / p + 1);
        Ok(None)
    }

    /// x modulo the prime at place i, for an odd prime.
    pub(super) fn remainder(&self, i: usize, x: u32) -> u32 {
        let low = self.magic[i].wrapping_mul(u64::from(x));
        ((u128::from(low) * u128::from(self.primes[i])) >> 64) as u32
    }
}

/// The multiplier of Knuth and Schroeppel: the k for which small primes divide the values of the
/// polynomials most often (Silverman, "The multiple polynomial quadratic sieve", Mathematics of
/// Computation 48, 1987). An odd prime p with (k n / p) = 1 divides two values in p, worth
/// 2 log(p) / (p - 1) each, and 2 is worth more the more often 8 divides them.
fn multiplier(n: &Integer, primes: &[u64]) -> Result<u32> {
    let mut scores = scores_of_two(n)?;
    for &p in primes {
        add_prime(n, p, &mut scores)?;
    }
    let best = (0..MULTIPLIERS.len()).max_by(|&a, &b| scores[a].total_cmp(&scores[b]));
    Ok(MULTIPLIERS[best.unwrap_or(0)])
}

/// What 2 is worth for each multiplier, less the cost of the multiplier itself. The values of the
/// polynomials are divisible by 8 when k n is 1 modulo 8, which is worth twice as much as 5.
fn scores_of_two(n: &Integer) -> Result<Vec<f64>> {
    let eight = n.modulo_word(&Modulus::new(8)?);
    let worth = |k: u32| match (eight * u64::from(k)) % 8 {
        1 => 2.0,
        5 => 1.0,
        _ => 0.5,
    };
    Ok(MULTIPLIERS.iter().map(|&k| worth(k) * 2f64.ln() - f64::from(k).ln() / 2.0).collect())
}

/// What one odd prime is worth for each multiplier.
fn add_prime(n: &Integer, p: u64, scores: &mut [f64]) -> Result<()> {
    let symbol = jacobi(n.modulo_word(&Modulus::new(p)?), p);
    let worth = (p as f64).ln() / (p - 1) as f64;
    for (score, &k) in scores.iter_mut().zip(&MULTIPLIERS) {
        *score += match u64::from(k) % p {
            0 => worth / 2.0,
            rest if symbol * jacobi(rest, p) == 1 => 2.0 * worth,
            _ => 0.0,
        };
    }
    Ok(())
}
