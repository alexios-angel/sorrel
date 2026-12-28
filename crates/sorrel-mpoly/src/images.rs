//! How each ring gets common divisors from images in large fields.

use crate::gcd::Divisors;
use crate::question::{Question, Side, bounds_in};
use crate::rationals::numerators;
use crate::ring::{MPoly, MPolyRing};
use crate::search::{Found, Miss, Points, Support};
use sorrel_base::{Error, Limits, Random, Result};
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::{
    Field, Integers, LongPrimeField, PrimeField, Rationals, Remainders, Ring, word_primes,
};

/// How often a search is started again with other numbers. When a field has enough elements, the second
/// time is already rare.
const ATTEMPTS: usize = 64;

/// Says whether a multiple of the common divisor with this degree is right, and then gives the common
/// divisor.
pub(crate) type Confirm<'a, E> = dyn Fn(MPoly<E>, usize) -> Result<Option<MPoly<E>>> + 'a;

/// A ring whose elements have images in large fields.
pub(crate) trait Images: Divisors {
    /// Takes the greatest common divisor out of some numbers, and makes the first one of the rest a number
    /// that this ring prefers as a highest coefficient. Over a field, the divisor is 1.
    fn without_common_number(
        &self,
        numbers: &[Self::Element],
    ) -> (Self::Element, Vec<Self::Element>);

    /// The greatest common divisor of two such divisors.
    fn gcd_of_numbers(&self, a: &Self::Element, b: &Self::Element) -> Self::Element;

    /// Upper bounds for the exponents of the common divisor in these variables.
    fn bounds(
        &self,
        sides: &[Side<Self::Element>; 2],
        variables: &[usize],
        limits: &Limits,
    ) -> Result<Vec<usize>>;

    /// Finds the common divisor.
    fn find(
        ring: &MPolyRing<Self>,
        question: Question<Self::Element>,
        confirm: &Confirm<Self::Element>,
        limits: &Limits,
    ) -> Result<MPoly<Self::Element>>;
}

/// A miss that changes the question, or an error if it ends the search. Says whether the common divisor
/// is 1.
fn learn<E>(question: &mut Question<E>, miss: &Miss) -> Result<bool> {
    match miss {
        Miss::Stopped(error) => return Err(error.clone()),
        Miss::Lower(degree) => question.degree = *degree,
        Miss::Unlucky => {}
    }
    Ok(question.degree == 0)
}

impl Images for Integers {
    fn without_common_number(&self, numbers: &[Integer]) -> (Integer, Vec<Integer>) {
        let mut common = Integer::ZERO;
        for c in numbers {
            common = common.gcd(c);
            if common.is_one() {
                break;
            }
        }
        let signed = if numbers[0].is_negative() { -&common } else { common.clone() };
        let rest = match signed.is_one() {
            true => numbers.to_vec(),
            false => numbers.iter().map(|c| c.exact_quotient(&signed)).collect(),
        };
        (common, rest)
    }

    fn gcd_of_numbers(&self, a: &Integer, b: &Integer) -> Integer {
        a.gcd(b)
    }

    fn bounds(
        &self,
        sides: &[Side<Integer>; 2],
        variables: &[usize],
        limits: &Limits,
    ) -> Result<Vec<usize>> {
        let field = word_primes().next().ok_or_else(no_more_primes)?;
        bounds_in(&field, |c| field.integer(c), sides, variables, limits)
    }

    /// Searches modulo primes, until the numbers that have all these remainders divide both polynomials.
    fn find(
        ring: &MPolyRing<Integers>,
        mut question: Question<Integer>,
        confirm: &Confirm<Integer>,
        limits: &Limits,
    ) -> Result<MPoly<Integer>> {
        let mut random = Random::new(2);
        let mut known: Option<Known> = None;
        for field in word_primes() {
            let support = known.as_ref().map(|known| &known.support);
            let there = |c: &Integer| field.integer(c);
            let found = question.search(&field, there, support, &mut random, limits);
            let (support, image) = match found {
                Ok(found) => found,
                Err(miss) if learn(&mut question, &miss)? => return Ok(ring.one()),
                Err(_) => {
                    known = None;
                    continue;
                }
            };
            let so_far = known.get_or_insert_with(|| Known::new(support, image.len()));
            so_far.has_changed = so_far.remainders.add(&field, &image);
            if let Some(common) = so_far.candidate(ring, &question, confirm)? {
                return Ok(common);
            }
            if !so_far.has_changed {
                known = None;
            }
        }
        Err(no_more_primes())
    }
}

/// What the primes so far say about a multiple of a common divisor.
struct Known {
    support: Support,
    remainders: Remainders,
    /// Whether the last prime has changed a number.
    has_changed: bool,
}

impl Known {
    fn new(support: Support, count: usize) -> Known {
        Known { support, remainders: Remainders::new(count), has_changed: true }
    }

    /// The common divisor if there are enough primes, unless it is clear that they are too few.
    fn candidate(
        &self,
        ring: &MPolyRing<Integers>,
        question: &Question<Integer>,
        confirm: &Confirm<Integer>,
    ) -> Result<Option<MPoly<Integer>>> {
        let numbers = self.remainders.numbers();
        // Numbers that look random have about the size of the modulus. Smaller ones may be right.
        let bits = self.remainders.modulus().bits();
        if self.has_changed && numbers.iter().any(|c| c.bits() + 12 > bits) {
            return Ok(None);
        }
        confirm(question.polynomial(ring, &self.support, numbers)?, question.degree)
    }
}

/// The error if there were no more primes, which can't happen: there are more than 10^17 of them.
fn no_more_primes() -> Error {
    Error::unsupported("numbers that need more primes than one word has")
}

/// Searches again and again until a candidate is right.
fn find_by_attempts<R: Images>(
    ring: &MPolyRing<R>,
    mut question: Question<R::Element>,
    confirm: &Confirm<R::Element>,
    mut search: impl FnMut(
        usize,
        &Question<R::Element>,
        &mut Random,
    ) -> Found<(Support, Vec<R::Element>)>,
) -> Result<MPoly<R::Element>> {
    let mut random = Random::new(3);
    for attempt in 0..ATTEMPTS {
        let (support, numbers) = match search(attempt, &question, &mut random) {
            Ok(found) => found,
            Err(miss) if learn(&mut question, &miss)? => return Ok(ring.one()),
            Err(_) => continue,
        };
        let multiple = question.polynomial(ring, &support, numbers)?;
        if let Some(common) = confirm(multiple, question.degree)? {
            return Ok(common);
        }
    }
    let size = ring.base().size();
    Err(Error::unsupported(format!("this common divisor over a field with only {size} elements")))
}

/// The numbers over the first one.
fn monic<F: Field>(field: &F, numbers: &[F::Element]) -> (F::Element, Vec<F::Element>) {
    let mut numbers = numbers.to_vec();
    if let Ok(inverse) = field.inverse(&numbers[0])
        && !field.is_one(&inverse)
    {
        field.scale(&mut numbers, &inverse);
    }
    (field.one(), numbers)
}

/// Fields that use themselves.
macro_rules! images_in_itself {
    ($([$($generic:tt)*] $field:ty),*) => {$(
        impl<$($generic)*> Images for $field {
            fn without_common_number(
                &self,
                numbers: &[Self::Element],
            ) -> (Self::Element, Vec<Self::Element>) {
                monic(self, numbers)
            }
            fn gcd_of_numbers(&self, _: &Self::Element, _: &Self::Element) -> Self::Element {
                self.one()
            }
            fn bounds(
                &self,
                sides: &[Side<Self::Element>; 2],
                variables: &[usize],
                limits: &Limits,
            ) -> Result<Vec<usize>> {
                bounds_in(self, Clone::clone, sides, variables, limits)
            }
            fn find(
                ring: &MPolyRing<Self>,
                question: Question<Self::Element>,
                confirm: &Confirm<Self::Element>,
                limits: &Limits,
            ) -> Result<MPoly<Self::Element>> {
                find_by_attempts(ring, question, confirm, |_, question, random| {
                    question.search(ring.base(), Clone::clone, None, random, limits)
                })
            }
        }
    )*};
}

images_in_itself!([] SmallField, [] LongPrimeField, [F: Points] ExtensionField<F>);

/// A field with a given prime number of elements, or one above it that has more.
enum Larger {
    Same,
    Small(SmallField),
    Long(ExtensionField<PrimeField>),
}

impl Larger {
    /// The smallest of them with at least so many elements.
    fn new(field: &PrimeField, elements: u128, limits: &Limits) -> Result<Larger> {
        let p = field.modulus().value();
        let (mut size, mut degree) = (u128::from(p), 1);
        while size < elements {
            size = size.saturating_mul(p.into());
            degree += 1;
        }
        Ok(match (degree, size) {
            (1, _) => Larger::Same,
            (_, 0..=0x1_0000) => Larger::Small(SmallField::new(p, degree, "a", limits)?),
            _ => Larger::Long(ExtensionField::new(*field, degree, "a", limits)?),
        })
    }
}

impl Images for PrimeField {
    fn without_common_number(&self, numbers: &[u64]) -> (u64, Vec<u64>) {
        monic(self, numbers)
    }

    fn gcd_of_numbers(&self, _: &u64, _: &u64) -> u64 {
        1
    }

    fn bounds(
        &self,
        sides: &[Side<u64>; 2],
        variables: &[usize],
        limits: &Limits,
    ) -> Result<Vec<usize>> {
        let largest = sides.iter().flat_map(|side| &side.highest).max().copied().unwrap_or(0);
        match Larger::new(self, u128::from(largest + 2) << 6, limits)? {
            Larger::Same => bounds_in(self, |c| *c, sides, variables, limits),
            Larger::Small(field) => {
                bounds_in(&field, |c| field.integer(&(*c).into()), sides, variables, limits)
            }
            Larger::Long(field) => {
                bounds_in(&field, |c| field.element(&[*c]), sides, variables, limits)
            }
        }
    }

    fn find(
        ring: &MPolyRing<PrimeField>,
        question: Question<u64>,
        confirm: &Confirm<u64>,
        limits: &Limits,
    ) -> Result<MPoly<u64>> {
        find_by_attempts(ring, question, confirm, |attempt, question, random| {
            match Larger::new(ring.base(), question.elements(attempt), limits)? {
                Larger::Same => question.search(ring.base(), |c| *c, None, random, limits),
                Larger::Small(field) => {
                    let there = |c: &u64| field.integer(&(*c).into());
                    let (support, numbers) =
                        question.search(&field, there, None, random, limits)?;
                    Ok((support, back(numbers.iter().map(|&c| field.polynomial(c)))?))
                }
                Larger::Long(field) => {
                    let there = |c: &u64| field.element(&[*c]);
                    let (support, numbers) =
                        question.search(&field, there, None, random, limits)?;
                    Ok((support, back(numbers.into_iter())?))
                }
            }
        })
    }
}

/// The numbers of the prime field that these polynomials are, unless there are others.
fn back(numbers: impl Iterator<Item = Vec<u64>>) -> Found<Vec<u64>> {
    let number = |f: Vec<u64>| match f[..] {
        [] => Ok(0),
        [c] => Ok(c),
        _ => Err(Miss::Unlucky),
    };
    numbers.map(number).collect()
}

/// Rings with the general way.
macro_rules! by_images {
    ($([$($generic:tt)*] $ring:ty),*) => {$(
        impl<$($generic)*> Divisors for $ring {
            fn common_divisor(
                ring: &MPolyRing<Self>,
                a: &MPoly<Self::Element>,
                b: &MPoly<Self::Element>,
                limits: &Limits,
            ) -> Result<MPoly<Self::Element>> {
                ring.gcd_by_images(a, b, limits)
            }
        }
    )*};
}

by_images!(
    [] Integers, [] PrimeField, [] LongPrimeField, [] SmallField, [F: Points] ExtensionField<F>
);

impl Divisors for Rationals {
    /// The common divisor of the numerators, with 1 as its highest coefficient.
    fn common_divisor(
        ring: &MPolyRing<Rationals>,
        a: &MPoly<Fraction>,
        b: &MPoly<Fraction>,
        limits: &Limits,
    ) -> Result<MPoly<Fraction>> {
        let common = ring.integers().gcd(&numerators(a).0, &numerators(b).0, limits)?;
        let Some(top) = common.coefficients.first().cloned() else { return Ok(ring.zero()) };
        let over = |c| Fraction::new(c, top.clone());
        let coefficients = common.coefficients.into_iter().map(over).collect::<Result<_>>()?;
        Ok(MPoly { words: common.words, monomials: common.monomials, coefficients })
    }
}
