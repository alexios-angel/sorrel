//! The factors over the integers of a polynomial in several variables that has no square factors
//! (Wang, "An improved multivariate polynomial factoring algorithm", 1978).
//!
//! The other variables are set to small integers, the image in the main variable x is factored, and
//! its factors are lifted back to all variables. The leading coefficients of the factors in x are
//! decided before that, from the factors of the leading coefficient of the polynomial and their values
//! at the point.
//!
//! Ported from FLINT 3.6.0, `src/fmpz_mpoly_factor/irred_wang.c` and
//! `src/fmpz_mpoly_factor/lcc_wang.c`:
//!
//! ```text
//! Copyright (C) 2020 Daniel Schultz
//! ```
//!
//! FLINT is under the GNU LGPL, version 3 or later. What was changed: of the first three images, the
//! one with the fewest factors is lifted, and later ones only when they have no more factors than any
//! image before; the degrees of the factors of all images narrow down the degrees that a factor can
//! have, which proves many polynomials irreducible without lifting; a point is given up when the
//! factors of the leading coefficient don't explain all of it, where FLINT tries Kaltofen's method;
//! and the factors are lifted modulo primes and checked over the integers by multiplying them out.
//!
//! Every answer is proven: the factors multiply out to the polynomial over the integers, and there are
//! as many as the image has irreducible factors, so none of them can be split further.

use crate::factor::{Factorization, line, positive, to_usize};
use crate::lift::{Fractions, Lifting, Shape};
use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Error, Limits, Random, Result};
use sorrel_int::Integer;
use sorrel_poly::PolyRing;
use sorrel_ring::{Integers, PrimeField, Remainders, Ring, ZZ, word_primes};

/// How many points are tried before the factorisation is refused.
const ATTEMPTS: usize = 400;

/// A polynomial without square factors and without a content in x, of degree at least 2 in x, with
/// what is known about it.
struct Problem<'a> {
    ring: &'a MPolyRing<Integers>,
    f: &'a MPoly<Integer>,
    /// The main variable, then the other variables that the polynomial has.
    places: Vec<usize>,
    /// The dense arrays for the degrees in them.
    shape: Shape,
    /// The coefficient of the highest power of x, and its factors.
    leading: MPoly<Integer>,
    parts: Factorization<Integer>,
    limits: &'a Limits,
}

/// The polynomial at a point of the other variables, as a polynomial in x, and its factors.
struct Image {
    point: Vec<Integer>,
    /// The content of the image, with the sign of its highest coefficient.
    content: Integer,
    /// The factors of the image, without a content and with a highest coefficient above 0.
    factors: Vec<Vec<Integer>>,
    /// The values of the factors of the leading coefficient at the point, if each has a prime factor
    /// that the content and the values before it don't have. Without them the image isn't lifted.
    values: Option<Vec<Integer>>,
}

/// What lifting modulo one prime gave.
enum Outcome {
    /// The prime divides something that it mustn't, so another one is needed.
    BadPrime,
    /// There are no such factors, so the point is no good.
    NoFactors,
    Lifted(Vec<Vec<u64>>),
}

/// The factors of a polynomial over the integers without square factors, without a content in `x`
/// and with a highest coefficient above 0, whose degree in `x` is at least 2 and which has other
/// variables too.
pub(crate) fn wang(
    ring: &MPolyRing<Integers>,
    f: &MPoly<Integer>,
    x: usize,
    limits: &Limits,
) -> Result<Vec<MPoly<Integer>>> {
    let problem = Problem::new(ring, f, x, limits)?;
    let mut possible = vec![true; problem.shape.sizes[0]];
    let (mut best, mut seen, mut fewest) = (None::<Image>, 0, usize::MAX);
    let mut random = Random::new(f.len() as u64);
    for attempt in 0..ATTEMPTS {
        limits.check()?;
        let Some(image) = problem.image(problem.point(attempt, &mut random))? else { continue };
        if !narrow(&mut possible, &image) {
            return Ok(vec![f.clone()]);
        }
        (seen, fewest) = (seen + 1, fewest.min(image.factors.len()));
        // The fewer factors an image has, the less there is to lift, and an image with more factors
        // than another one can't lift at all.
        if image.values.is_some()
            && best.as_ref().is_none_or(|b| image.factors.len() < b.factors.len())
        {
            best = Some(image);
        }
        let Some(image) = best.take_if(|b| seen >= 3 && b.factors.len() == fewest) else {
            continue;
        };
        if let Some(factors) = problem.lift(&image)? {
            return Ok(factors);
        }
    }
    Err(Error::unsupported(
        "factoring a polynomial for which no point gave factors that could be lifted",
    ))
}

/// Takes the degrees of the factors of an image into account: a factor of the polynomial has as its
/// degree the sum of the degrees of some of them. Says whether a degree between 0 and that of the
/// polynomial is still possible.
fn narrow(possible: &mut [bool], image: &Image) -> bool {
    let mut sums = vec![false; possible.len()];
    sums[0] = true;
    for degree in image.factors.iter().map(|u| u.len() - 1) {
        for sum in (degree..sums.len()).rev() {
            sums[sum] |= sums[sum - degree];
        }
    }
    possible.iter_mut().zip(sums).for_each(|(possible, sum)| *possible &= sum);
    possible[1..possible.len() - 1].iter().any(|&possible| possible)
}

impl Problem<'_> {
    fn new<'a>(
        ring: &'a MPolyRing<Integers>,
        f: &'a MPoly<Integer>,
        x: usize,
        limits: &'a Limits,
    ) -> Result<Problem<'a>> {
        let all = ring.degrees(f).unwrap_or_default();
        let others = (0..all.len()).filter(|&i| i != x && all[i] > 0);
        let places: Vec<usize> = [x].into_iter().chain(others).collect();
        let degrees = places.iter().map(|&i| to_usize(all[i])).collect::<Result<Vec<_>>>()?;
        // A dense form that is too large is refused before any work is done.
        let shape = Shape::new(&degrees)?;
        let parts = ring.coefficients_in(f, x)?;
        let leading = parts.into_iter().next().map_or_else(|| ring.zero(), |(_, c)| c);
        let parts = ring.factor(&leading, limits)?;
        Ok(Problem { ring, f, places, shape, leading, parts, limits })
    }

    /// The point to try next: all zeros first, then random ones whose entries grow slowly.
    fn point(&self, attempt: usize, random: &mut Random) -> Vec<Integer> {
        let size = 1 + attempt / 4;
        let entry =
            |random: &mut Random| Integer::from(random.below(2 * size + 1) as i64 - size as i64);
        let point = (1..self.places.len()).map(|_| entry(random));
        if attempt == 0 { vec![Integer::ZERO; self.places.len() - 1] } else { point.collect() }
    }

    /// The other variables with their values at a point.
    fn at(&self, point: &[Integer]) -> Vec<(usize, Integer)> {
        self.places[1..].iter().copied().zip(point.iter().cloned()).collect()
    }

    /// The image at a point and its factors, if it has the degree of the polynomial in x and no square
    /// factors.
    fn image(&self, point: Vec<Integer>) -> Result<Option<Image>> {
        let at = self.at(&point);
        if self.ring.evaluate(&self.leading, &at, self.limits)?.is_empty() {
            return Ok(None);
        }
        let image = self.ring.evaluate(self.f, &at, self.limits)?;
        let (image, _room) = line(self.ring, &image, self.places[0], self.limits)?;
        let found = sorrel_factor::factor(&PolyRing::new(ZZ, "x"), &image, self.limits)?;
        if found.factors.iter().any(|(_, exponent)| *exponent > 1) {
            return Ok(None);
        }
        let values = self.parts.factors.iter().map(|(l, _)| self.value(l, &at));
        let values = values.collect::<Result<Vec<_>>>()?;
        let values = Some(values).filter(|v| separated(v, &(&found.unit * &self.parts.unit)));
        let factors = found.factors.into_iter().map(|(u, _)| u).collect();
        Ok(Some(Image { point, content: found.unit, factors, values }))
    }

    /// The value of a polynomial without x at the point.
    fn value(&self, f: &MPoly<Integer>, at: &[(usize, Integer)]) -> Result<Integer> {
        let value = self.ring.evaluate(f, at, self.limits)?;
        Ok(value.coefficients().first().cloned().unwrap_or_default())
    }

    /// The factors from those of an image, or None if they don't lift to factors of the polynomial.
    fn lift(&self, image: &Image) -> Result<Option<Vec<MPoly<Integer>>>> {
        let ring = self.ring;
        let Some((m, leading)) = self.leading_coefficients(image)? else { return Ok(None) };
        let Some(starts) = self.starts(image, &leading)? else { return Ok(None) };
        let power = u64::try_from(leading.len() - 1).unwrap_or(u64::MAX);
        let target = ring.mul(&ring.constant(m.power(power)), self.f);
        let found = self.lift_over_integers(&target, &starts, &leading, &image.point)?;
        let primitive = |g: MPoly<Integer>| positive(ring, ring.primitive_part(&g).1);
        Ok(found.map(|factors| factors.into_iter().map(primitive).collect()))
    }

    /// The leading coefficients m d_i of the factors of m^(r - 1) f, and the number m, or None when the
    /// factors of the leading coefficient of f don't explain all of it at this point.
    fn leading_coefficients(
        &self,
        image: &Image,
    ) -> Result<Option<(Integer, Vec<MPoly<Integer>>)>> {
        let ring = self.ring;
        let Some(values) = &image.values else { return Ok(None) };
        let (mut divisors, mut product) = (Vec::new(), ring.one());
        for factor in &image.factors {
            let divisor = self.divisor(image, values, &factor[factor.len() - 1])?;
            product = ring.multiply(&product, &divisor, self.limits)?;
            divisors.push(divisor);
        }
        // When the leading coefficients are right, what is left is a number.
        let rest = match ring.divide_exactly(&self.leading, &product, self.limits) {
            Err(Error::NotInvertible(_)) => return Ok(None),
            rest => rest?,
        };
        let Some(m) = rest.coefficients().first().filter(|_| rest.is_constant()) else {
            return Ok(None);
        };
        let leading = divisors.iter().map(|d| ring.mul(&ring.constant(m.clone()), d)).collect();
        Ok(Some((m.clone(), leading)))
    }

    /// The part of the leading coefficient that the image factor with the highest coefficient `top`
    /// gets: the factors l_j of the leading coefficient whose values divide top times the content, and
    /// the part of top that these values don't explain.
    fn divisor(&self, image: &Image, values: &[Integer], top: &Integer) -> Result<MPoly<Integer>> {
        let ring = self.ring;
        let mut rest = top * &image.content;
        let (mut divisor, mut value) = (ring.one(), Integer::ONE);
        for ((l, _), v) in self.parts.factors.iter().zip(values).rev() {
            let count = remove(&mut rest, &v.abs());
            let power = ring.power_within(l, count, self.limits)?;
            divisor = ring.multiply(&divisor, &power, self.limits)?;
            value *= v.power(count);
        }
        let unexplained = top.exact_quotient(&top.gcd(&value));
        Ok(ring.mul(&ring.constant(unexplained), &divisor))
    }

    /// The factors of the image times the numbers that give them the right leading coefficients, if
    /// there are such numbers.
    fn starts(
        &self,
        image: &Image,
        leading: &[MPoly<Integer>],
    ) -> Result<Option<Vec<Vec<Integer>>>> {
        let at = self.at(&image.point);
        let mut starts = Vec::new();
        for (u, lead) in image.factors.iter().zip(leading) {
            let Some(scale) = self.value(lead, &at)?.checked_quotient(&u[u.len() - 1]) else {
                return Ok(None);
            };
            starts.push(u.iter().map(|c| c * &scale).collect());
        }
        Ok(Some(starts))
    }

    /// The factors of `f` over the integers, by lifting modulo primes until they are known, or None when
    /// the factors that the image has don't lift.
    fn lift_over_integers(
        &self,
        f: &MPoly<Integer>,
        starts: &[Vec<Integer>],
        leading: &[MPoly<Integer>],
        point: &[Integer],
    ) -> Result<Option<Vec<MPoly<Integer>>>> {
        let (bound, count) = (self.bound(f), starts.len() * self.shape.length());
        // Lifting keeps about eight arrays of words for each factor, and the integers that the
        // remainders stand for take two more arrays of numbers of up to `bound` bits.
        let _room = self.limits.room(count.saturating_mul(112 + bound / 4))?;
        let mut known = Remainders::new(count);
        for field in word_primes().take(bound / 61 + 8) {
            let lifted = match self.lift_modulo(&field, f, (starts, leading), point)? {
                Outcome::BadPrime => continue,
                Outcome::NoFactors => return Ok(None),
                Outcome::Lifted(lifted) => lifted,
            };
            let first = known.modulus().is_one();
            // Numbers that still change with a new prime are rarely known yet.
            if known.add(&field, &lifted.concat()) && !first && known.modulus().bits() <= bound {
                continue;
            }
            let factors = self.multiplies_to(self.polys_of(&known.numbers())?, f)?;
            if factors.is_some() || known.modulus().bits() > bound {
                return Ok(factors);
            }
        }
        Ok(None)
    }

    /// The bits that a coefficient of a factor of `f` can need, with its sign: a factor of a polynomial
    /// with degrees d_i has coefficients of at most 2^(d_1 + ... + d_n) times the length of the
    /// polynomial (Mignotte, "Some useful bounds", 1982; the Mahler measure is multiplicative and at least
    /// 1 for polynomials over the integers).
    fn bound(&self, f: &MPoly<Integer>) -> usize {
        let largest = f.coefficients().iter().map(Integer::bits).max().unwrap_or(0);
        let length = largest + f.len().checked_ilog2().unwrap_or(0) as usize / 2 + 1;
        let degrees: usize = self.shape.sizes.iter().map(|size| size - 1).sum();
        degrees + length + 2
    }

    /// The factors modulo one prime, shifted back from the point.
    fn lift_modulo(
        &self,
        field: &PrimeField,
        f: &MPoly<Integer>,
        given: (&[Vec<Integer>], &[MPoly<Integer>]),
        point: &[Integer],
    ) -> Result<Outcome> {
        let Some((lines, fractions)) = self.lines(field, given.0)? else {
            return Ok(Outcome::BadPrime);
        };
        let shifts: Vec<u64> = point.iter().map(|a| field.integer(a)).collect();
        let image = self.dense(field, f, 0, &shifts)?;
        let tops = self.tops(field, given, &shifts)?;
        let lifting = Lifting { shape: &self.shape, field, limits: self.limits };
        let Some(mut factors) = lifting.lift(&image, lines, &tops, fractions)? else {
            return Ok(Outcome::NoFactors);
        };
        shift_back(&self.shape, field, &mut factors, &shifts);
        Ok(Outcome::Lifted(factors))
    }

    /// The factors of the image modulo the prime, as long as a polynomial in x of the degree of f, and
    /// their partial fractions, or None when the prime divides a highest coefficient or two of them
    /// have a common factor modulo the prime.
    fn lines(
        &self,
        field: &PrimeField,
        starts: &[Vec<Integer>],
    ) -> Result<Option<(Vec<Vec<u64>>, Fractions)>> {
        let mut lines = Vec::new();
        for u in starts {
            let mut line: Vec<u64> = u.iter().map(|c| field.integer(c)).collect();
            if line[line.len() - 1] == 0 {
                return Ok(None);
            }
            line.resize(self.shape.sizes[0], 0);
            lines.push(line);
        }
        Ok(Fractions::new(field, &lines, self.limits)?.map(|fractions| (lines, fractions)))
    }

    /// The leading coefficients as dense arrays at the highest powers of x of their factors, moved to
    /// the point.
    fn tops(
        &self,
        field: &PrimeField,
        given: (&[Vec<Integer>], &[MPoly<Integer>]),
        point: &[u64],
    ) -> Result<Vec<Vec<u64>>> {
        let each = given.1.iter().zip(given.0);
        each.map(|(lead, u)| self.dense(field, lead, u.len() - 1, point)).collect()
    }

    /// A polynomial over the integers as a dense array modulo the prime, its exponents of x raised by
    /// `raise`, and moved to the point.
    fn dense(
        &self,
        field: &PrimeField,
        f: &MPoly<Integer>,
        raise: usize,
        point: &[u64],
    ) -> Result<Vec<u64>> {
        let mut values = vec![0; self.shape.length()];
        for (exponents, c) in self.ring.terms(f) {
            let at = self.index(&exponents).map(|at| at + raise).filter(|&at| at < values.len());
            let Some(at) = at else {
                return Err(Error::invalid("a term outside the degrees of the polynomial"));
            };
            values[at] = field.integer(c);
        }
        shift_all(&self.shape, field, &mut values, point);
        Ok(values)
    }

    /// Where the term with these exponents stands in a dense array, if it is inside the shape.
    fn index(&self, exponents: &[u64]) -> Option<usize> {
        let mut at = 0;
        for ((place, step), size) in
            self.places.iter().zip(&self.shape.steps).zip(&self.shape.sizes)
        {
            let e = usize::try_from(exponents[*place]).ok().filter(|e| e < size)?;
            at += e * step;
        }
        Some(at)
    }

    /// The polynomials over the integers with the coefficients of dense arrays, one after the other.
    fn polys_of(&self, numbers: &[Integer]) -> Result<Vec<MPoly<Integer>>> {
        numbers.chunks_exact(self.shape.length()).map(|line| self.poly_of(line)).collect()
    }

    /// The polynomial over the integers with the coefficients of a dense array.
    fn poly_of(&self, numbers: &[Integer]) -> Result<MPoly<Integer>> {
        let (shape, count) = (&self.shape, self.ring.variables().len());
        let mut terms = Vec::new();
        for (at, c) in numbers.iter().enumerate().filter(|(_, c)| !c.is_zero()) {
            let mut exponents = vec![0; count];
            for ((place, step), size) in self.places.iter().zip(&shape.steps).zip(&shape.sizes) {
                exponents[*place] = (at / step % size) as u64;
            }
            terms.push((exponents, c.clone()));
        }
        self.ring.from_terms(terms)
    }

    /// The factors if they multiply out to `f`.
    fn multiplies_to(
        &self,
        factors: Vec<MPoly<Integer>>,
        f: &MPoly<Integer>,
    ) -> Result<Option<Vec<MPoly<Integer>>>> {
        let mut product = self.ring.one();
        for factor in &factors {
            product = self.ring.multiply(&product, factor, self.limits)?;
        }
        Ok((product == *f).then_some(factors))
    }
}

/// Moves a dense polynomial to the point: y_i becomes y_i + a_i.
fn shift_all(shape: &Shape, field: &PrimeField, f: &mut [u64], point: &[u64]) {
    for (i, a) in point.iter().enumerate().filter(|(_, a)| **a != 0) {
        shape.shift(field, f, i + 1, *a);
    }
}

/// Moves dense polynomials back from the point: y_i becomes y_i - a_i.
fn shift_back(shape: &Shape, field: &PrimeField, factors: &mut [Vec<u64>], point: &[u64]) {
    let back: Vec<u64> = point.iter().map(|a| field.negate(a)).collect();
    factors.iter_mut().for_each(|g| shift_all(shape, field, g, &back));
}

/// Whether each value of a factor of the leading coefficient has a prime factor that neither the
/// earlier values nor `first` have (after Wang; FLINT's form needs no factoring of integers). Then the
/// values tell which factors of the leading coefficient go to which factor of the image.
fn separated(values: &[Integer], first: &Integer) -> bool {
    let mut seen = vec![first.abs()];
    for value in values {
        if value.abs() <= Integer::ONE {
            return false;
        }
        let rest = seen.iter().rev().fold(value.abs(), without_primes_of);
        if rest.is_one() {
            return false;
        }
        seen.push(rest);
    }
    true
}

/// `n` without the prime factors of `d`, for `n` and `d` above 0.
fn without_primes_of(mut n: Integer, d: &Integer) -> Integer {
    let mut common = d.clone();
    while !common.is_one() && !n.is_one() {
        common = common.gcd(&n);
        n = n.exact_quotient(&common);
    }
    n
}

/// Divides `n` by `d` as often as it goes, and says how often that was. `d` is at least 2.
fn remove(n: &mut Integer, d: &Integer) -> u64 {
    let mut count = 0;
    while let Some(quotient) = n.checked_quotient(d).filter(|_| !n.is_zero()) {
        *n = quotient;
        count += 1;
    }
    count
}
