//! Greatest common divisors.
//!
//! Everything that is easy comes first: common numbers and monomials, variables that only one of both has,
//! and variables that the common divisor can't have. For the rest, `search` finds a candidate, and a
//! proof follows: the candidate divides both, and the common divisor has no higher degree.

use crate::images::Images;
use crate::question::{Question, Side};
use crate::ring::{MPoly, MPolyRing};
use crate::{Multivariate, Pair};
use sorrel_base::{Error, Limits, Result, Room};
use sorrel_poly::Coefficients;
use sorrel_ring::Ring;
use std::cmp::Reverse;

/// A ring that knows how to find common divisors of polynomials in several variables over it.
pub trait Divisors: Coefficients + Multivariate {
    /// The greatest common divisor in the form that this ring prefers: with 1 as its highest coefficient
    /// over a field, and with a highest coefficient above zero over the integers.
    fn common_divisor(
        ring: &MPolyRing<Self>,
        a: &MPoly<Self::Element>,
        b: &MPoly<Self::Element>,
        limits: &Limits,
    ) -> Result<MPoly<Self::Element>>;
}

impl<R: Divisors> MPolyRing<R> {
    /// The greatest common divisor. Over a field its highest coefficient is 1, and over the integers it is
    /// above zero.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// let (sum, difference) = (ring.add(&x, &y), ring.sub(&x, &y));
    /// let (f, g) = (ring.mul(&sum, &difference), ring.mul(&sum, &sum));
    /// assert_eq!(ring.gcd(&f, &g, &Limits::none()), Ok(sum));
    /// ```
    pub fn gcd(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        R::common_divisor(self, a, b, limits)
    }

    /// The greatest common divisor, and the two polynomials divided by it. If both are 0, all three are 0.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// let (f, g) = (ring.mul(&x, &y), ring.mul(&x, &x));
    /// assert_eq!(ring.cofactors(&f, &g, &Limits::none()), Ok([x.clone(), y, x]));
    /// ```
    pub fn cofactors(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        limits: &Limits,
    ) -> Result<[MPoly<R::Element>; 3]> {
        let common = self.gcd(a, b, limits)?;
        if common.is_empty() {
            return Ok([common.clone(), common.clone(), common]);
        }
        let over = |f| self.divide_exactly(f, &common, limits);
        let (a, b) = (over(a)?, over(b)?);
        Ok([common, a, b])
    }

    /// The least common multiple, in the same form as [`MPolyRing::gcd`].
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// let (f, g) = (ring.mul(&x, &y), ring.mul(&x, &x));
    /// let multiple = ring.lcm(&f, &g, &Limits::none()).unwrap();
    /// assert_eq!(ring.text(&multiple), "x**2*y");
    /// ```
    pub fn lcm(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let [_, a, _] = self.cofactors(a, b, limits)?;
        let product = self.multiply(&a, b, limits)?;
        // The greatest common divisor of a polynomial with itself is this polynomial in the right form.
        self.gcd(&product, &product, limits)
    }

    /// The content with respect to one variable, and the polynomial divided by it. The content is the
    /// greatest common divisor of the coefficients of all powers of this variable.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// // x^2 y + x y^2
    /// let f = ring.from_terms([([2, 1], 1.into()), ([1, 2], 1.into())]).unwrap();
    /// let (content, rest) = ring.primitive_part_in(&f, 0, &Limits::none()).unwrap();
    /// assert_eq!([content, rest].map(|f| ring.text(&f)), ["y", "x**2 + x*y"]);
    /// ```
    pub fn primitive_part_in(
        &self,
        f: &MPoly<R::Element>,
        i: usize,
        limits: &Limits,
    ) -> Result<Pair<R::Element>> {
        let parts = self.coefficients_in(f, i)?.into_iter().map(|(_, part)| part).collect();
        let content = self.gcd_of_all(parts, limits)?;
        if content.is_empty() {
            return Ok((content.clone(), content));
        }
        let rest = self.divide_exactly(f, &content, limits)?;
        Ok((content, rest))
    }

    /// The greatest common divisor of any number of polynomials.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// let list = vec![ring.mul(&x, &y), ring.mul(&x, &x), ring.add(&x, &ring.mul(&x, &y))];
    /// assert_eq!(ring.gcd_of_all(list, &Limits::none()), Ok(x));
    /// ```
    pub fn gcd_of_all(
        &self,
        mut list: Vec<MPoly<R::Element>>,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        // Short polynomials have short common divisors, and those of two are often those of all.
        list.sort_by_key(MPoly::len);
        let mut list = list.into_iter();
        let mut common = self.zero();
        if let Some(first) = list.next() {
            common = self.gcd(&first, &first, limits)?;
        }
        for f in list {
            if common.is_constant() && self.base().is_one(&common.coefficients[0]) {
                break;
            }
            if common.is_empty() || !self.is_multiple(&f, &common, limits)? {
                common = self.gcd(&common, &f, limits)?;
            }
        }
        Ok(common)
    }

    /// Whether the first polynomial is a multiple of the second one, which isn't 0.
    pub(crate) fn is_multiple(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        limits: &Limits,
    ) -> Result<bool> {
        match self.divide_exactly(a, b, limits) {
            Ok(_) => Ok(true),
            Err(Error::NotInvertible(_)) => Ok(false),
            Err(error) => Err(error),
        }
    }
}

impl<E> MPoly<E> {
    /// Whether this is a number, but not 0.
    pub(crate) fn is_constant(&self) -> bool {
        self.len() == 1 && self.monomials.iter().all(|&word| word == 0)
    }
}

/// How the exponents of two polynomials become smaller without a change to their common divisors.
struct Shift {
    /// The exponents of the largest monomial that divides the first polynomial, and the second one.
    lowest: [Vec<u64>; 2],
    /// The greatest common divisor of all exponents of a variable after that.
    steps: Vec<u64>,
}

impl Shift {
    /// `rows` has the exponents of each term, for so many variables.
    fn new(rows: [Vec<u64>; 2], variables: usize) -> Shift {
        let mut lowest = [0, 1].map(|_| vec![u64::MAX; variables]);
        let mut steps = vec![0; variables];
        for (rows, lowest) in rows.iter().zip(&mut lowest) {
            for row in rows.chunks_exact(variables) {
                lowest.iter_mut().zip(row).for_each(|(low, e)| *low = e.min(low).to_owned());
            }
            for row in rows.chunks_exact(variables) {
                let above = row.iter().zip(&*lowest).map(|(e, low)| e - low);
                steps.iter_mut().zip(above).for_each(|(step, e)| *step = gcd_of_words(*step, e));
            }
        }
        // A variable that is only in the monomials has a zero here.
        steps.iter_mut().for_each(|step| *step = (*step).max(1));
        Shift { lowest, steps }
    }

    /// The exponent of a variable in one of both polynomials after the change.
    fn down(&self, side: usize, variable: usize, e: u64) -> u64 {
        (e - self.lowest[side][variable]) / self.steps[variable]
    }

    /// The exponent of a variable in the common divisor before the change.
    fn up(&self, variable: usize, e: u64) -> u64 {
        e * self.steps[variable] + self.lowest[0][variable].min(self.lowest[1][variable])
    }
}

fn gcd_of_words(a: u64, b: u64) -> u64 {
    // Most exponents are multiples of the number so far, and that is often 1.
    let (mut a, mut b) = (b, a);
    while b != 0 {
        (a, b) = (b, if b == 1 { 0 } else { a % b });
    }
    a
}

/// A polynomial, seen as one in a main variable.
struct Split<E> {
    /// The greatest common divisor of its coefficients, which don't have the main variable.
    content: MPoly<E>,
    /// The highest one of them, over the content.
    top: MPoly<E>,
    /// The polynomial over the content.
    rest: MPoly<E>,
}

/// Sorts variables, which come with bounds for the exponents of the common divisor.
fn main_first<E>(sides: &[Side<E>; 2], mut variables: Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    // Those with the highest exponents come first, while few monomials are known.
    variables.sort_by_key(|&(_, bound)| Reverse(bound));
    // The main variable is best when its highest coefficient is short.
    let count = |k: usize| sides[0].count_highest(k).min(sides[1].count_highest(k));
    let main = (0..variables.len()).min_by_key(|&i| count(variables[i].0)).unwrap_or(0);
    variables[..=main].rotate_right(1);
    variables
}

#[allow(private_bounds)] // Nothing here can be seen from outside.
impl<R: Images> MPolyRing<R> {
    /// The greatest common divisor over a ring that has images in large fields.
    pub(crate) fn gcd_by_images(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        limits.check()?;
        let longer = if a.is_empty() { b } else { a };
        if longer.is_empty() {
            return Ok(self.zero());
        }
        if a.is_empty() || b.is_empty() || a == b {
            let (number, f) = self.without_number(longer);
            return Ok(self.times_number(f, number));
        }
        let [(number_a, a), (number_b, b)] = [a, b].map(|f| self.without_number(f));
        let number = self.base().gcd_of_numbers(&number_a, &number_b);
        let shift = Shift::new([self.rows(&a), self.rows(&b)], self.fields());
        let a = self.with_exponents(a, |i, e| shift.down(0, i, e))?;
        let b = self.with_exponents(b, |i, e| shift.down(1, i, e))?;
        let common = self.gcd_of_primitive([&a, &b], limits)?;
        // The ways to it give the answer a sign or a highest coefficient of their own, so here it gets
        // the one that the ring's order prefers.
        let (_, common) = self.without_number(&self.with_exponents(common, |i, e| shift.up(i, e))?);
        Ok(self.times_number(common, number))
    }

    /// A polynomial over the common number of its coefficients, with a highest coefficient as the ring
    /// prefers it, and this number.
    fn without_number(&self, f: &MPoly<R::Element>) -> (R::Element, MPoly<R::Element>) {
        let (number, coefficients) = self.base().without_common_number(&f.coefficients);
        (number, MPoly { words: f.words, monomials: f.monomials.clone(), coefficients })
    }

    /// The product with a number that isn't 0.
    fn times_number(&self, mut f: MPoly<R::Element>, number: R::Element) -> MPoly<R::Element> {
        if !self.base().is_one(&number) {
            self.base().scale(&mut f.coefficients, &number);
        }
        f
    }

    /// The polynomial with other exponents, each given by the variable and the old one.
    fn with_exponents(
        &self,
        f: MPoly<R::Element>,
        change: impl Fn(usize, u64) -> u64,
    ) -> Result<MPoly<R::Element>> {
        let (width, old) = (self.fields(), self.rows(&f));
        let new: Vec<u64> = old.iter().enumerate().map(|(i, &e)| change(i % width, e)).collect();
        if new == old {
            return Ok(f);
        }
        let rows = new.chunks_exact(width).map(|row| &row[..self.variables().len()]);
        self.from_terms(rows.zip(f.coefficients))
    }

    /// The greatest common divisor of two polynomials that no number and no monomial divides.
    fn gcd_of_primitive(
        &self,
        pair: [&MPoly<R::Element>; 2],
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        if pair.iter().any(|f| f.len() == 1) {
            return Ok(self.one());
        }
        let sides = pair.map(|f| Side::new(self.rows(f), self.fields(), &f.coefficients));
        let is_there = |i: usize, k: usize| sides[i].highest[k] > 0;
        let used = (0..self.fields()).filter(|&k| is_there(0, k) || is_there(1, k));
        let (shared, others) = used.partition::<Vec<_>, _>(|&k| is_there(0, k) && is_there(1, k));
        if !others.is_empty() {
            return self.gcd_without(&others, pair, limits);
        }
        if let [x] = shared[..] {
            return self.gcd_in_one(x, pair, limits);
        }
        // How large the exponents of the common divisor can be at most.
        let bounds = self.base().bounds(&sides, &shared, limits)?;
        let (absent, present) = (0..shared.len()).partition::<Vec<_>, _>(|&i| bounds[i] == 0);
        if present.is_empty() {
            return Ok(self.one());
        }
        if !absent.is_empty() {
            let absent: Vec<usize> = absent.into_iter().map(|i| shared[i]).collect();
            return self.gcd_without(&absent, pair, limits);
        }
        let variables = shared.into_iter().zip(bounds).collect();
        self.gcd_in_several(&main_first(&sides, variables), pair, limits)
    }

    /// The greatest common divisor when it can't have these variables. Then it divides the coefficients of
    /// all products of their powers.
    fn gcd_without(
        &self,
        variables: &[usize],
        pair: [&MPoly<R::Element>; 2],
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let key = |exponents: &[u64]| variables.iter().map(|&k| exponents[k]).collect::<Vec<_>>();
        let mut parts = Vec::new();
        for f in pair {
            parts.extend(self.group(f, key, variables)?.into_values());
        }
        self.gcd_of_all(parts, limits)
    }

    /// The greatest common divisor of two polynomials in the same single variable.
    fn gcd_in_one(
        &self,
        x: usize,
        [a, b]: [&MPoly<R::Element>; 2],
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let (a, _room) = self.list_in(a, x, limits)?;
        let (b, _more) = self.list_in(b, x, limits)?;
        let common = self.base().gcd_polys(&a, &b, limits)?;
        let term = |(e, c)| {
            let mut exponents = vec![0; self.variables().len()];
            exponents[x] = e as u64;
            (exponents, c)
        };
        let terms = common.into_iter().enumerate().filter(|(_, c)| !self.base().is_zero(c));
        self.from_terms(terms.map(term))
    }

    /// The coefficients of a polynomial in a single variable, from the constant on.
    fn list_in(
        &self,
        f: &MPoly<R::Element>,
        x: usize,
        limits: &Limits,
    ) -> Result<(Vec<R::Element>, Room)> {
        let length = self.degrees(f).map_or(0, |degrees| degrees[x] + 1);
        let length = usize::try_from(length).unwrap_or(usize::MAX);
        let room = limits.room(length.saturating_mul(size_of::<R::Element>()))?;
        let mut list = vec![self.base().zero(); length];
        self.terms(f).for_each(|(exponents, c)| list[exponents[x] as usize].clone_from(c));
        Ok((list, room))
    }

    /// The greatest common divisor of two polynomials that both have these variables, of which the first
    /// one is the main one. With each variable comes a bound for its exponents in the answer.
    fn gcd_in_several(
        &self,
        variables: &[(usize, usize)],
        [a, b]: [&MPoly<R::Element>; 2],
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let (x, degree) = variables[0];
        let (a, b) = (self.split_in(a, x, limits)?, self.split_in(b, x, limits)?);
        let content = self.gcd(&a.content, &b.content, limits)?;
        // When it has the degree of one of both, it is very probably that one.
        for (f, other) in [(&a.rest, &b.rest), (&b.rest, &a.rest)] {
            if self.degree_in(f, x) == degree && self.is_multiple(other, f, limits)? {
                return self.multiply(&content, f, limits);
            }
        }
        let factor = self.gcd(&a.top, &b.top, limits)?;
        let pair = [&a.rest, &b.rest];
        let question = Question::new(self, [pair[0], pair[1], &factor], variables)?;
        let confirm = |multiple, degree| self.confirm(pair, multiple, x, degree, limits);
        self.multiply(&content, &R::find(self, question, &confirm, limits)?, limits)
    }

    /// Takes out the content with respect to a variable.
    fn split_in(
        &self,
        f: &MPoly<R::Element>,
        x: usize,
        limits: &Limits,
    ) -> Result<Split<R::Element>> {
        let parts: Vec<_> = self.coefficients_in(f, x)?.into_iter().map(|(_, c)| c).collect();
        let top = parts[0].clone();
        // The content divides the highest coefficient, and no number divides all coefficients.
        let content = if top.is_constant() { self.one() } else { self.gcd_of_all(parts, limits)? };
        if self.is_one(&content) {
            return Ok(Split { content, top, rest: f.clone() });
        }
        let top = self.divide_exactly(&top, &content, limits)?;
        let rest = self.divide_exactly(f, &content, limits)?;
        Ok(Split { content, top, rest })
    }

    fn degree_in(&self, f: &MPoly<R::Element>, x: usize) -> usize {
        self.degrees(f).and_then(|degrees| usize::try_from(degrees[x]).ok()).unwrap_or(0)
    }

    /// The common divisor of two polynomials without content with respect to the variable x, if this is a
    /// multiple of it by a factor without x.
    ///
    /// The common divisor has at most the given degree in x. So when a common divisor has this degree, the
    /// greatest one can only have a factor without x more, and that would be a content.
    fn confirm(
        &self,
        [a, b]: [&MPoly<R::Element>; 2],
        multiple: MPoly<R::Element>,
        x: usize,
        degree: usize,
        limits: &Limits,
    ) -> Result<Option<MPoly<R::Element>>> {
        if multiple.is_empty() || self.degree_in(&multiple, x) != degree {
            return Ok(None);
        }
        let common = self.split_in(&self.without_number(&multiple).1, x, limits)?.rest;
        let is_right =
            self.is_multiple(a, &common, limits)? && self.is_multiple(b, &common, limits)?;
        Ok(is_right.then_some(common))
    }
}
