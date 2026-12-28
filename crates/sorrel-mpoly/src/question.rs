//! What the search for a common divisor has to know, for any field that the coefficients are mapped to.

use crate::packing::Packing;
use crate::ring::{MPoly, MPolyRing};
use crate::search::{Found, Points, Search, Support};
use crate::tree::Tree;
use sorrel_base::{Error, Limits, Random, Result};
use sorrel_ring::Ring;

/// One of two polynomials whose common divisor is wanted.
pub(crate) struct Side<'a, E> {
    /// The exponents of each term, for all variables of the ring.
    rows: Vec<u64>,
    /// The largest exponent of each variable.
    pub highest: Vec<u64>,
    numbers: &'a [E],
}

impl<'a, E> Side<'a, E> {
    pub fn new(rows: Vec<u64>, variables: usize, numbers: &'a [E]) -> Side<'a, E> {
        let mut highest = vec![0; variables];
        for row in rows.chunks_exact(variables) {
            highest.iter_mut().zip(row).for_each(|(high, &e)| *high = e.max(*high));
        }
        Side { rows, highest, numbers }
    }

    /// The exponents of a variable in all terms.
    fn exponents(&self, k: usize) -> impl Iterator<Item = usize> {
        self.rows.chunks_exact(self.highest.len()).map(move |row| row[k] as usize)
    }

    /// How many terms have the highest exponent of a variable.
    pub fn count_highest(&self, k: usize) -> usize {
        self.exponents(k).filter(|&e| e as u64 == self.highest[k]).count()
    }

    /// The value of each term when the variables get these numbers.
    fn values<F: Points>(
        &self,
        field: &F,
        there: impl Fn(&E) -> F::Element,
        points: &[(usize, F::Element)],
        limits: &Limits,
    ) -> Result<Vec<F::Element>> {
        let mut values: Vec<_> = self.numbers.iter().map(there).collect();
        for (k, point) in points {
            let _room = self.room::<F>(*k, limits)?;
            let mut powers = vec![field.one()];
            while powers.len() <= self.highest[*k] as usize {
                powers.push(field.mul(&powers[powers.len() - 1], point));
            }
            for (value, e) in values.iter_mut().zip(self.exponents(*k)).filter(|(_, e)| *e > 0) {
                *value = field.mul(value, &powers[e]);
            }
        }
        Ok(values)
    }

    /// The sums of these values for each exponent of a variable, without zeros at the end.
    fn sums<F: Points>(
        &self,
        field: &F,
        k: usize,
        values: &[F::Element],
        limits: &Limits,
    ) -> Result<Vec<F::Element>> {
        let _room = self.room::<F>(k, limits)?;
        let mut sums = vec![field.zero(); self.highest[k] as usize + 1];
        self.exponents(k).zip(values).for_each(|(e, value)| field.add_to(&mut sums[e], value));
        while sums.last().is_some_and(|c| field.is_zero(c)) {
            sums.pop();
        }
        Ok(sums)
    }

    /// Asks for the memory of a list with a number for each power of a variable.
    fn room<F: Ring>(&self, k: usize, limits: &Limits) -> Result<sorrel_base::Room> {
        let length = usize::try_from(self.highest[k] + 1).unwrap_or(usize::MAX);
        limits.room(length.saturating_mul(size_of::<F::Element>()))
    }
}

/// Upper bounds for the exponents of a common divisor in the variables that both sides have.
///
/// With random numbers in the places of all other variables, a common divisor of both is still one of the
/// images, and it keeps its degree when the highest coefficient of one side doesn't become 0. The terms
/// have a number for the last variable, too. That only gives the image of a multiple of this variable,
/// and all degrees are the same.
pub(crate) fn bounds_in<E, F: Points>(
    field: &F,
    there: impl Fn(&E) -> F::Element,
    sides: &[Side<E>; 2],
    variables: &[usize],
    limits: &Limits,
) -> Result<Vec<usize>> {
    let mut random = Random::new(1);
    let points = variables.iter().map(|&k| (k, field.random_unit(&mut random)));
    let points: Vec<_> = points.collect();
    let values_a = sides[0].values(field, &there, &points, limits)?;
    let values_b = sides[1].values(field, &there, &points, limits)?;
    let bound = |&k: &usize| {
        let [a, b] = [sides[0].highest[k], sides[1].highest[k]].map(|e| e as usize);
        let of_a = sides[0].sums(field, k, &values_a, limits)?;
        let of_b = sides[1].sums(field, k, &values_b, limits)?;
        if of_a.len() <= a && of_b.len() <= b {
            return Ok(a.min(b));
        }
        let common = field.gcd_polys(&of_a, &of_b, limits)?;
        Ok(a.min(b).min(common.len() - 1))
    };
    variables.iter().map(bound).collect()
}

/// Two polynomials without content with respect to a main variable, and a multiple of the highest
/// coefficient of their common divisor.
pub(crate) struct Question<E> {
    trees: [Tree; 3],
    /// The coefficients in the order of the last nodes of the trees.
    numbers: [Vec<E>; 3],
    /// The variables of the ring that belong to the levels of the trees.
    variables: Vec<usize>,
    /// The most that the common divisor's degree in the main variable can be.
    pub degree: usize,
    /// The same for the other variables and the multiple of the common divisor.
    bounds: Vec<usize>,
}

impl<E: Clone> Question<E> {
    /// The question for two polynomials and the multiple of the highest coefficient. The variables come
    /// with the largest exponents that the common divisor can have, and the first one is the main one.
    pub fn new<R: Ring<Element = E>>(
        ring: &MPolyRing<R>,
        polynomials: [&MPoly<E>; 3],
        variables: &[(usize, usize)],
    ) -> Result<Question<E>> {
        let (variables, mut bounds): (Vec<_>, Vec<_>) = variables.iter().copied().unzip();
        let factor = ring.degrees(polynomials[2]).unwrap_or_default();
        bounds.iter_mut().zip(&variables).for_each(|(bound, &k)| *bound += factor[k] as usize);
        let degree = bounds.remove(0);
        let [a, b, factor] = polynomials.map(|f| tree(ring, f, &variables));
        let ((a, of_a), (b, of_b), (factor, of_factor)) = (a?, b?, factor?);
        let (trees, numbers) = ([a, b, factor], [of_a, of_b, of_factor]);
        Ok(Question { trees, numbers, variables, degree, bounds })
    }

    /// How many elements a field should have for a try. When it has fewer, too many of them have special
    /// images. Each try that fails asks for more.
    pub fn elements(&self, attempt: usize) -> u128 {
        let degrees: usize = self.trees.iter().filter_map(|tree| tree.first().next()).sum();
        let largest = self.bounds.iter().copied().max().unwrap_or(0) + degrees + 2;
        (largest as u128) << (6 + 3 * attempt).min(64)
    }

    /// Searches in a field, for known monomials if there are any.
    pub fn search<F: Points>(
        &self,
        field: &F,
        there: impl Fn(&E) -> F::Element,
        known: Option<&Support>,
        random: &mut Random,
        limits: &Limits,
    ) -> Found<(Support, Vec<F::Element>)> {
        let numbers = [0, 1, 2].map(|i| self.numbers[i].iter().map(&there).collect());
        let (trees, bounds) = (&self.trees, &self.bounds);
        let mut search = Search { field, trees, degree: self.degree, bounds, random, limits };
        match known {
            None => search.discover(&numbers),
            Some(support) => {
                Ok((support.clone(), search.known(support.tree.top(), &numbers, support)?))
            }
        }
    }

    /// The polynomial with these monomials and numbers.
    pub fn polynomial<R: Ring<Element = E>>(
        &self,
        ring: &MPolyRing<R>,
        support: &Support,
        numbers: Vec<E>,
    ) -> Result<MPoly<E>> {
        let terms = support.tree.rows().into_iter().zip(numbers).map(|(row, c)| {
            let mut exponents = vec![0; ring.variables().len()];
            self.variables.iter().zip(row).for_each(|(&k, e)| exponents[k] = e);
            (exponents, c)
        });
        ring.from_terms(terms)
    }
}

/// The monomials of a polynomial as a tree of these variables, and its coefficients in the same order.
fn tree<R: Ring>(
    ring: &MPolyRing<R>,
    f: &MPoly<R::Element>,
    variables: &[usize],
) -> Result<(Tree, Vec<R::Element>)> {
    let rows = ring.rows(f);
    let largest = rows.iter().fold(0, |all, e| all | e);
    if largest >> 32 != 0 {
        return Err(Error::unsupported("common divisors with exponents from 2^32 on"));
    }
    let rows = rows.chunks_exact(ring.fields());
    let rows = rows.flat_map(|row| variables.iter().map(|&k| row[k])).collect::<Vec<_>>();
    let row = |t: usize| &rows[t * variables.len()..][..variables.len()];
    let packing = Packing::for_number(variables.len(), largest)?;
    let mut keys = Vec::with_capacity(f.len() * packing.words());
    (0..f.len()).for_each(|t| packing.pack(row(t), &mut keys));
    let key = |t: usize| &keys[t * packing.words()..][..packing.words()];
    let mut order: Vec<usize> = (0..f.len()).collect();
    order.sort_unstable_by(|&s, &t| key(t).cmp(key(s)));
    let sorted: Vec<u32> = order.iter().flat_map(|&t| row(t)).map(|&e| e as u32).collect();
    let numbers = order.iter().map(|&t| f.coefficients[t].clone()).collect();
    Ok((Tree::new(&sorted, variables.len()), numbers))
}
