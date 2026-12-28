//! The elliptic curve method, which finds the small factors of a large number (Lenstra, "Factoring
//! integers with elliptic curves", Annals of Mathematics 126, 1987).
//!
//! A curve modulo n is a curve modulo every prime p of n at once. A multiple of a point by the
//! product of all small prime powers is the point at infinity modulo p as soon as the number of
//! points of the curve modulo p has only small prime factors, and then p divides the coordinate Z.
//! Each curve has another number of points, so a factor that one curve misses, another may find.
//!
//! The curves are those of Montgomery, B y^2 = x^3 + A x^2 + x, with points written only by X / Z,
//! and multiples are taken by his ladder (Montgomery, "Speeding the Pollard and elliptic curve
//! methods of factorization", Mathematics of Computation 48, 1987). The curves are chosen with
//! Suyama's parameters, which make the number of points a multiple of 12.
//!
//! A second stage finds a factor whose number of points has one more prime up to 50 times the
//! bound, in the way of Montgomery's paper: with D = 210, every such prime q is m D + j or m D - j
//! for a j below D / 2, and the multiple by q is at infinity modulo p when the multiples by m D and
//! by j have the same x-coordinate there, which shows in the product of X_mD Z_j - X_j Z_mD.

use crate::sieve::Primes;
use sorrel_base::{Limits, Result};
use sorrel_int::{Integer, Montgomery, Scratch};

/// The bound of the prime powers in a multiple, and how many curves are tried with it. They find a
/// factor of about 12, 15, 20 and 25 digits in turn, as the tables of Zimmermann and Dodson,
/// "20 years of ECM" (2006) say for a second stage of 100 times the bound, with a few more curves
/// for this shorter second stage. Beside a prime of 80 digits, four random primes of each size were
/// found here: those of 15 digits in at most 0.05 s, of 20 digits in 1.2 to 4.4 s, and of 25 digits
/// in 7.6 to 41 s.
pub(crate) const LEVELS: [(u64, u32); 4] = [(600, 12), (2_000, 30), (11_000, 110), (50_000, 350)];

/// How much further than the bound of the first stage the second one goes.
const SECOND: u64 = 50;

/// The step D of the second stage. The multiples by the odd numbers below its half are kept.
const STEP: u64 = 210;

/// The work of the curves of one level: the prime powers of the first stage multiplied into words,
/// and the primes of the second.
struct Plan {
    bound: u64,
    steps: Vec<u64>,
    primes: Vec<u64>,
}

/// A point by its coordinates X and Z, as residues.
#[derive(Clone)]
struct Point {
    x: Vec<u64>,
    z: Vec<u64>,
}

/// One curve modulo n: (A + 2) / 4, and memory for the steps.
struct Curve<'f, 'a> {
    field: &'f Montgomery<'a>,
    a24: Vec<u64>,
    spare: [Vec<u64>; 4],
    scratch: Scratch,
}

/// What a choice of parameters gave.
enum Start {
    Curve(Integer, Point),
    /// The parameters could not be inverted, which shows a factor.
    Factor(Integer),
    /// The parameters were no curve modulo n, without showing a factor.
    Useless,
}

/// A factor of n other than 1 and n, found by the curves of the given levels, or nothing if none of
/// them found one. The number has to be odd and composite.
///
/// Every answer divides n, because it is a greatest common divisor with n.
pub(crate) fn find_small_factor(
    n: &Integer,
    levels: &[(u64, u32)],
    limits: &Limits,
) -> Result<Option<Integer>> {
    let field = Montgomery::new(n, limits)?;
    let bounds = levels.iter().flat_map(|&(bound, curves)| (0..curves).map(move |_| bound));
    let mut plan = Plan { bound: 0, steps: Vec::new(), primes: Vec::new() };
    for (index, bound) in bounds.enumerate() {
        limits.check()?;
        if plan.bound != bound {
            let primes = Primes::new(bound + 1, SECOND * bound, limits).collect::<Result<_>>()?;
            plan = Plan { bound, steps: prime_powers(bound, limits)?, primes };
        }
        // Each curve has its own sigma, from 7 on.
        if let Some(factor) = try_curve(n, &field, 7 + index as u64, &plan, limits)? {
            return Ok(Some(factor));
        }
    }
    Ok(None)
}

/// The prime powers up to the bound, each the largest of its prime, multiplied into words.
fn prime_powers(bound: u64, limits: &Limits) -> Result<Vec<u64>> {
    let mut words = vec![1u64];
    for prime in Primes::new(2, bound + 1, limits) {
        let prime = prime?;
        let mut power = prime;
        while power <= bound / prime {
            power *= prime;
        }
        match words.last().and_then(|last| last.checked_mul(power)) {
            Some(product) => *words.last_mut().unwrap_or(&mut 1) = product,
            None => words.push(power),
        }
    }
    Ok(words)
}

/// One curve: the multiple of its point by all the prime powers, and the factor that shows, else
/// the second stage, and the factor that shows there.
fn try_curve(
    n: &Integer,
    field: &Montgomery,
    sigma: u64,
    plan: &Plan,
    limits: &Limits,
) -> Result<Option<Integer>> {
    let (a24, mut point) = match suyama(n, field, sigma)? {
        Start::Curve(a24, point) => (a24, point),
        Start::Factor(factor) => return Ok(Some(factor)),
        Start::Useless => return Ok(None),
    };
    let mut curve = Curve::new(field, &a24)?;
    for (i, &step) in plan.steps.iter().enumerate() {
        if i % 16 == 0 {
            limits.check()?;
        }
        curve.multiply(&mut point, step)?;
    }
    let mut found = field.leave(&point.z)?.gcd_within(n, limits)?;
    if found.is_one() {
        let product = curve.second_stage(&point, &plan.primes, limits)?;
        found = field.leave(&product)?.gcd_within(n, limits)?;
    }
    Ok(Some(found).filter(|found| !found.is_one() && found != n))
}

/// The curve and the point of Suyama's parameters for sigma: with u = sigma^2 - 5 and v = 4 sigma,
/// the point is (u^3 : v^3) and (A + 2) / 4 = (v - u)^3 (3u + v) / (16 u^3 v).
fn suyama(n: &Integer, field: &Montgomery, sigma: u64) -> Result<Start> {
    let [x, z, above, below] = parameters(n, sigma)?;
    let common = below.gcd(n);
    if !common.is_one() {
        return Ok(if &common == n { Start::Useless } else { Start::Factor(common) });
    }
    let a24 = (above * below.inverse_mod(n)?).div_rem(n)?.1;
    let point = Point { x: field.enter(&x)?, z: field.enter(&z)? };
    Ok(Start::Curve(a24, point))
}

/// u^3, v^3, and the numbers above and below the line of (A + 2) / 4, modulo n.
fn parameters(n: &Integer, sigma: u64) -> Result<[Integer; 4]> {
    let reduce = |x: Integer| -> Result<Integer> { Ok(x.div_rem(n)?.1) };
    let sigma = Integer::from(sigma);
    let u = reduce(&sigma * &sigma - 5)?;
    let v = reduce(&sigma * 4)?;
    let cube = |x: &Integer| reduce(x * x * x);
    let (x, z) = (cube(&u)?, cube(&v)?);
    let above = reduce(cube(&reduce(&v - &u)?)? * (&u * 3 + &v))?;
    let below = reduce(&x * &v * 16)?;
    Ok([x, z, above, below])
}

impl<'f, 'a> Curve<'f, 'a> {
    fn new(field: &'f Montgomery<'a>, a24: &Integer) -> Result<Curve<'f, 'a>> {
        let a24 = field.enter(a24)?;
        let spare = [a24.clone(), a24.clone(), a24.clone(), a24.clone()];
        Ok(Curve { field, a24, spare, scratch: field.scratch() })
    }

    /// The point times k, by the ladder, which keeps the difference of two multiples at the point.
    fn multiply(&mut self, point: &mut Point, k: u64) -> Result<()> {
        if k < 2 {
            return Ok(());
        }
        let base = point.clone();
        let mut high = point.clone();
        self.double(&mut high)?;
        for place in (0..63 - k.leading_zeros()).rev() {
            if k >> place & 1 == 1 {
                self.add(point, &high, &base)?;
                self.double(&mut high)?;
            } else {
                self.add(&mut high, point, &base)?;
                self.double(point)?;
            }
        }
        Ok(())
    }

    /// The product of X_mD Z_j - X_j Z_mD for every prime q = m D +- j, as a residue.
    fn second_stage(&mut self, q: &Point, primes: &[u64], limits: &Limits) -> Result<Vec<u64>> {
        let small = self.odd_multiples(q)?;
        let mut product = self.field.enter(&Integer::ONE)?;
        if primes.is_empty() {
            return Ok(product);
        }
        // The primes are above the bound, so m is at least 3, and the multiples by m D and
        // (m - 1) D are the two that the steps of D go on from.
        let mut m = (primes[0] + STEP / 2) / STEP;
        let [mut step, mut current, mut before] = [q.clone(), q.clone(), q.clone()];
        self.multiply(&mut step, STEP)?;
        self.multiply(&mut current, m * STEP)?;
        self.multiply(&mut before, (m - 1) * STEP)?;
        for (i, &prime) in primes.iter().enumerate() {
            if i % 256 == 0 {
                limits.check()?;
            }
            while m < (prime + STEP / 2) / STEP {
                let mut next = current.clone();
                self.add(&mut next, &step, &before)?;
                before = std::mem::replace(&mut current, next);
                m += 1;
            }
            // The prime is m D + j or m D - j, for an odd j.
            let j = prime.abs_diff(m * STEP) / 2;
            self.cross(&mut product, &current, &small[j as usize])?;
        }
        Ok(product)
    }

    /// The multiples of the point by 1, 3, 5 and so on up to D / 2. Each one is the one before
    /// plus twice the point, whose difference is the one before that.
    fn odd_multiples(&mut self, q: &Point) -> Result<Vec<Point>> {
        let mut double = q.clone();
        self.double(&mut double)?;
        let mut all = vec![q.clone()];
        // The point before Q would be -Q, which has the same x-coordinate.
        let mut previous = q.clone();
        while all.len() <= (STEP / 4) as usize {
            let last = all[all.len() - 1].clone();
            let mut next = last.clone();
            self.add(&mut next, &double, &previous)?;
            previous = last;
            all.push(next);
        }
        Ok(all)
    }

    /// `product = product (X_r Z_s - X_s Z_r)`, which is 0 modulo p when r and s have the same
    /// x-coordinate modulo p.
    fn cross(&mut self, product: &mut [u64], r: &Point, s: &Point) -> Result<()> {
        let Curve { field, spare: [first, second, copy, _], scratch, .. } = self;
        field.mul(first, &r.x, &s.z, scratch)?;
        field.mul(second, &s.x, &r.z, scratch)?;
        field.sub(first, second)?;
        copy.copy_from_slice(product);
        field.mul(product, copy, first, scratch)
    }

    /// 2P: X = (X + Z)^2 (X - Z)^2, and Z = 4XZ ((X - Z)^2 + (A + 2) / 4 4XZ).
    fn double(&mut self, p: &mut Point) -> Result<()> {
        let Curve { field, a24, spare: [sum, difference, more, _], scratch } = self;
        sum.copy_from_slice(&p.x);
        field.add(sum, &p.z)?;
        field.square(sum, scratch)?;
        difference.copy_from_slice(&p.x);
        field.sub(difference, &p.z)?;
        field.square(difference, scratch)?;
        field.mul(&mut p.x, sum, difference, scratch)?;
        // (X + Z)^2 - (X - Z)^2 = 4XZ.
        field.sub(sum, difference)?;
        field.mul(more, a24, sum, scratch)?;
        field.add(more, difference)?;
        field.mul(&mut p.z, sum, more, scratch)
    }

    /// P + Q from P, Q and P - Q, which is never the point at infinity here.
    fn add(&mut self, p: &mut Point, q: &Point, difference: &Point) -> Result<()> {
        let Curve { field, spare: [first, second, u, v], scratch, .. } = self;
        first.copy_from_slice(&p.x);
        field.sub(first, &p.z)?;
        second.copy_from_slice(&q.x);
        field.add(second, &q.z)?;
        field.mul(u, first, second, scratch)?;
        first.copy_from_slice(&p.x);
        field.add(first, &p.z)?;
        second.copy_from_slice(&q.x);
        field.sub(second, &q.z)?;
        field.mul(v, first, second, scratch)?;
        first.copy_from_slice(u);
        field.add(first, v)?;
        field.square(first, scratch)?;
        field.mul(&mut p.x, &difference.z, first, scratch)?;
        first.copy_from_slice(u);
        field.sub(first, v)?;
        field.square(first, scratch)?;
        field.mul(&mut p.z, &difference.x, first, scratch)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn number(text: &str) -> Integer {
        Integer::from_text(text, &Limits::none()).unwrap()
    }

    /// Factors of 11 to 15 digits next to the prime 2^127 - 1, which the curves find quickly.
    #[test]
    fn finds_small_factors_of_large_numbers() {
        let none = Limits::none();
        let large = Integer::from(2).power(127) - 1;
        for small in ["10000000019", "1000000000039", "100000000000031"] {
            let n = number(small) * &large;
            let found = find_small_factor(&n, &LEVELS[..2], &none).unwrap();
            assert_eq!(found, Some(number(small)), "{n}");
        }
    }

    /// Multiples by a product are multiples by its factors one after the other, as the same point
    /// X / Z, modulo a prime.
    #[test]
    fn multiples_compose() {
        let none = Limits::none();
        let p = Integer::from(2).power(127) - 1;
        let field = Montgomery::new(&p, &none).unwrap();
        let Ok(Start::Curve(a24, point)) = suyama(&p, &field, 11) else { panic!("no curve") };
        let mut curve = Curve::new(&field, &a24).unwrap();
        let mut x_of = |k: &[u64]| x_of_multiple(&mut curve, &point, k, &p);
        let once = x_of(&[2 * 3 * 5 * 7 * 1009]);
        assert_eq!(x_of(&[1009, 7, 5 * 3, 2]), once);
        assert_eq!(x_of(&[2, 3, 5, 7, 1009]), once);
        assert_ne!(x_of(&[2 * 3 * 5 * 7 * 1013]), once);
    }

    /// X / Z of the multiple of a point by the product of some numbers, one after the other.
    fn x_of_multiple(curve: &mut Curve, point: &Point, k: &[u64], p: &Integer) -> Integer {
        let mut multiple = point.clone();
        k.iter().for_each(|&k| curve.multiply(&mut multiple, k).unwrap());
        let [x, z] = [&multiple.x, &multiple.z].map(|c| curve.field.leave(c).unwrap());
        (x * z.inverse_mod(p).unwrap()).div_rem(p).unwrap().1
    }
}
