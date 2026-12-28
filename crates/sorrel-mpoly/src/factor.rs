//! Factoring over the integers and the fractions: square-free parts first, then the factors of each.

use crate::lift::LARGEST;
use crate::rationals::{numerators, times_fraction};
use crate::ring::{MPoly, MPolyRing};
use crate::wang::wang;
use sorrel_base::{Error, Limits, Result, Room};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::PolyRing;
use sorrel_ring::{Integers, Rationals, Ring, ZZ};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::ops::Range;

/// A polynomial as a unit times powers of polynomials, with their exponents.
///
/// In a factorisation the polynomials have no factors of their own. In a square-free factorisation they
/// have no square factors and nothing in common, and there is one for each exponent. Over the integers
/// each has coefficients without a common divisor and a highest term with a coefficient above 0. The
/// polynomial 0 has the unit 0 and no factors.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_mpoly::{MPolyRing, Order};
/// use sorrel_ring::{Ring, ZZ};
/// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
/// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
/// let f = ring.mul(&ring.power(&x, 2), &ring.sub(&y, &x));
/// let found = ring.factor(&f, &Limits::none()).unwrap();
/// assert_eq!(found.unit, -1);
/// assert_eq!(found.factors, [(ring.sub(&x, &y), 1), (x, 2)]);
/// ```
#[derive(Clone, PartialEq, Debug)]
pub struct Factorization<E> {
    /// The number that is left.
    pub unit: E,
    /// The polynomials with their exponents. A factorisation has them in the order of SymPy's
    /// `factor_list`: by the degree in the first variable, then by the exponent, then by the
    /// coefficients as SymPy's nested lists compare, also when the ring has another order of terms. A
    /// square-free factorisation has them by their exponents, from the lowest one up.
    pub factors: Vec<(MPoly<E>, usize)>,
}

impl MPolyRing<Integers> {
    /// The factors that have no factors of their own, with their exponents, in the order that SymPy
    /// gives them: by the degree in the first variable, then by the exponent, then by the coefficients
    /// in the order of the variables.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// // 2 y - 2 x^2 y
    /// let f = ring.mul(&ring.sub(&ring.one(), &ring.power(&x, 2)), &ring.add(&y, &y));
    /// let found = ring.factor(&f, &Limits::none()).unwrap();
    /// let texts: Vec<_> = found.factors.iter().map(|(g, _)| ring.text(g)).collect();
    /// assert_eq!(found.unit, -2);
    /// assert_eq!(texts, ["y", "x - 1", "x + 1"]);
    /// ```
    pub fn factor(&self, f: &MPoly<Integer>, limits: &Limits) -> Result<Factorization<Integer>> {
        let parts = self.square_free(f, limits)?;
        let mut factors = Vec::new();
        for (part, exponent) in parts.factors {
            factors.extend(irreducible(self, &part, limits)?.into_iter().map(|g| (g, exponent)));
        }
        factors.sort_by(|a, b| sympy_order(self, a, b));
        Ok(Factorization { unit: parts.unit, factors })
    }

    /// The square-free factorisation f = u a_1 a_2^2 a_3^3 ..., without the parts that are 1, as SymPy's
    /// `sqf_list` gives it.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// // 3 x y^2 (x + y)^2
    /// let square = ring.power(&ring.mul(&y, &ring.add(&x, &y)), 2);
    /// let f = ring.mul(&ring.integer(&3.into()), &ring.mul(&x, &square));
    /// let parts = ring.square_free(&f, &Limits::none()).unwrap();
    /// let texts: Vec<_> = parts.factors.iter().map(|(g, e)| (ring.text(g), *e)).collect();
    /// assert_eq!(parts.unit, 3);
    /// assert_eq!(texts, [("x".to_string(), 1), ("x*y + y**2".to_string(), 2)]);
    /// ```
    pub fn square_free(
        &self,
        f: &MPoly<Integer>,
        limits: &Limits,
    ) -> Result<Factorization<Integer>> {
        let Some(first) = f.coefficients().first() else {
            return Ok(Factorization { unit: Integer::ZERO, factors: Vec::new() });
        };
        let (mut unit, mut rest) = self.primitive_part(f);
        if first.is_negative() {
            (unit, rest) = (-unit, self.negate(&rest));
        }
        let (monomial, rest) = self.without_monomial(&rest)?;
        let mut parts = square_free_parts(self, &rest, limits)?;
        for (i, e) in monomial.iter().enumerate().filter(|(_, e)| **e > 0) {
            merge(self, &mut parts, (self.generator(i)?, to_usize(*e)?));
        }
        parts.sort_by_key(|(_, exponent)| *exponent);
        Ok(Factorization { unit, factors: parts })
    }

    /// The exponents of the largest monomial that divides a polynomial, and the polynomial divided by it.
    fn without_monomial(&self, f: &MPoly<Integer>) -> Result<(Vec<u64>, MPoly<Integer>)> {
        let mut lowest: Option<Vec<u64>> = None;
        for (exponents, _) in self.terms(f) {
            let low = lowest.get_or_insert_with(|| exponents.clone());
            low.iter_mut().zip(&exponents).for_each(|(low, e)| *low = (*low).min(*e));
        }
        let lowest = lowest.unwrap_or_default();
        if lowest.iter().all(|&e| e == 0) {
            return Ok((lowest, f.clone()));
        }
        let mut terms = Vec::new();
        for (exponents, c) in self.terms(f) {
            let lower: Vec<u64> = exponents.iter().zip(&lowest).map(|(e, low)| e - low).collect();
            terms.push((lower, c.clone()));
        }
        Ok((lowest, self.from_terms(terms)?))
    }
}

impl MPolyRing<Rationals> {
    /// The factors that have no factors of their own, as over the integers and in the same order: each
    /// has integers as its coefficients, and the unit takes the rest.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Fraction;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{QQ, Ring};
    /// let ring = MPolyRing::new(QQ, ["a", "b"], Order::Lex).unwrap();
    /// let [a, b] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// // (3 a + 2 b)^2 / 7
    /// let sum = ring.add(&ring.mul(&ring.integer(&3.into()), &a), &ring.add(&b, &b));
    /// let seventh = ring.constant(Fraction::new(1, 7).unwrap());
    /// let f = ring.mul(&seventh, &ring.power(&sum, 2));
    /// let found = ring.factor(&f, &Limits::none()).unwrap();
    /// assert_eq!(found.unit, Fraction::new(1, 7).unwrap());
    /// assert_eq!(found.factors, [(sum, 2)]);
    /// ```
    pub fn factor(&self, f: &MPoly<Fraction>, limits: &Limits) -> Result<Factorization<Fraction>> {
        let (above, below) = numerators(f);
        let found = self.integers().factor(&above, limits)?;
        let unit = Fraction::new(found.unit, below)?;
        let each = found.factors.into_iter();
        let factors = each.map(|(g, e)| Ok((times_fraction(g, &Fraction::ONE)?, e)));
        Ok(Factorization { unit, factors: factors.collect::<Result<_>>()? })
    }

    /// The square-free factorisation, as SymPy's `sqf_list` gives it over the fractions: each part has 1
    /// as the coefficient of its highest term, and the unit is that of the polynomial.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Fraction;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{QQ, Ring};
    /// let ring = MPolyRing::new(QQ, ["a", "b"], Order::Lex).unwrap();
    /// let [a, b] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// let sum = ring.add(&ring.mul(&ring.integer(&3.into()), &a), &ring.add(&b, &b));
    /// let seventh = ring.constant(Fraction::new(1, 7).unwrap());
    /// let f = ring.mul(&seventh, &ring.power(&sum, 2));
    /// let parts = ring.square_free(&f, &Limits::none()).unwrap();
    /// assert_eq!(parts.unit, Fraction::new(9, 7).unwrap());
    /// assert_eq!(ring.text(&parts.factors[0].0), "a + 2*b/3");
    /// ```
    pub fn square_free(
        &self,
        f: &MPoly<Fraction>,
        limits: &Limits,
    ) -> Result<Factorization<Fraction>> {
        let found = self.integers().square_free(&numerators(f).0, limits)?;
        let unit = f.coefficients().first().cloned().unwrap_or(Fraction::ZERO);
        let mut parts = Vec::new();
        for (g, e) in found.factors {
            let top = Fraction::from(g.coefficients()[0].clone());
            parts.push((times_fraction(g, &top.inverse()?)?, e));
        }
        Ok(Factorization { unit, factors: parts })
    }
}

/// The parts a_i with their exponents i, from the lowest exponent on, of a polynomial whose
/// coefficients have no common divisor, whose highest term has a coefficient above 0, and which no
/// variable divides.
///
/// The parts of the polynomial divided by its content in the first variable that it has come from
/// Yun's algorithm in that variable (Yun, "On square-free decomposition algorithms", 1976), and those of
/// the content from this function again.
fn square_free_parts(
    ring: &MPolyRing<Integers>,
    f: &MPoly<Integer>,
    limits: &Limits,
) -> Result<Vec<(MPoly<Integer>, usize)>> {
    let degrees = ring.degrees(f).unwrap_or_default();
    let Some(x) = degrees.iter().position(|&d| d > 0) else {
        return Ok(Vec::new());
    };
    let (content, f) = ring.primitive_part_in(f, x, limits)?;
    let mut parts = yun(ring, &f, x, limits)?;
    for part in square_free_parts(ring, &content, limits)? {
        merge(ring, &mut parts, part);
    }
    Ok(parts)
}

/// The square-free parts of a polynomial without a content in `x`, by Yun's algorithm in `x`.
fn yun(
    ring: &MPolyRing<Integers>,
    f: &MPoly<Integer>,
    x: usize,
    limits: &Limits,
) -> Result<Vec<(MPoly<Integer>, usize)>> {
    let [_, mut rest, slope] = ring.cofactors(f, &ring.derivative(f, x)?, limits)?;
    let mut change = ring.sub(&slope, &ring.derivative(&rest, x)?);
    let mut parts = Vec::new();
    for exponent in 1.. {
        if rest.is_constant() {
            break;
        }
        limits.check()?;
        let [part, next, over] = ring.cofactors(&rest, &change, limits)?;
        change = ring.sub(&over, &ring.derivative(&next, x)?);
        rest = next;
        if !part.is_constant() {
            parts.push((part, exponent));
        }
    }
    Ok(parts)
}

/// Adds a part to the list: it is multiplied into the part with the same exponent, if there is one.
fn merge(
    ring: &MPolyRing<Integers>,
    parts: &mut Vec<(MPoly<Integer>, usize)>,
    part: (MPoly<Integer>, usize),
) {
    match parts.iter_mut().find(|(_, e)| *e == part.1) {
        Some((old, _)) => *old = ring.mul(old, &part.0),
        None => parts.push(part),
    }
}

/// The factors of a polynomial without square factors, whose coefficients have no common divisor and
/// whose highest term has a coefficient above 0.
fn irreducible(
    ring: &MPolyRing<Integers>,
    f: &MPoly<Integer>,
    limits: &Limits,
) -> Result<Vec<MPoly<Integer>>> {
    let (monomial, f) = ring.without_monomial(f)?;
    let mut factors = Vec::new();
    for (i, _) in monomial.iter().enumerate().filter(|(_, e)| **e > 0) {
        factors.push(ring.generator(i)?);
    }
    let degrees = ring.degrees(&f).unwrap_or_default();
    let present: Vec<usize> = (0..degrees.len()).filter(|&i| degrees[i] > 0).collect();
    match present[..] {
        [] => {}
        [x] => factors.extend(in_one_variable(ring, &f, x, limits)?),
        _ => factors.extend(in_several(ring, &f, &present, limits)?),
    }
    Ok(factors)
}

/// The factors of a polynomial as above in at least two variables, with respect to the variable of the
/// lowest degree: those of its content in that variable, and those of the rest.
fn in_several(
    ring: &MPolyRing<Integers>,
    f: &MPoly<Integer>,
    present: &[usize],
    limits: &Limits,
) -> Result<Vec<MPoly<Integer>>> {
    let degrees = ring.degrees(f).unwrap_or_default();
    // A leading coefficient with fewer terms has fewer factors to share out.
    let mut keys = Vec::new();
    for &i in present {
        let leading = ring.coefficients_in(f, i)?.into_iter().next().map_or(0, |(_, c)| c.len());
        keys.push(((degrees[i], leading), i));
    }
    let x = keys.iter().min().map_or(present[0], |(_, i)| *i);
    let (content, rest) = ring.primitive_part_in(f, x, limits)?;
    if !content.is_constant() {
        let mut factors = irreducible(ring, &content, limits)?;
        factors.extend(irreducible(ring, &rest, limits)?);
        return Ok(factors);
    }
    if degrees[x] == 1 {
        return Ok(vec![rest]);
    }
    wang(ring, &rest, x, limits)
}

/// The factors of a polynomial as above in only the variable `x`.
fn in_one_variable(
    ring: &MPolyRing<Integers>,
    f: &MPoly<Integer>,
    x: usize,
    limits: &Limits,
) -> Result<Vec<MPoly<Integer>>> {
    let (line, _room) = line(ring, f, x, limits)?;
    let found = sorrel_factor::factor(&PolyRing::new(ZZ, "x"), &line, limits)?;
    let mut factors = Vec::new();
    for (g, _) in found.factors {
        let mut terms = Vec::new();
        for (e, c) in g.into_iter().enumerate().filter(|(_, c)| !c.is_zero()) {
            let mut exponents = vec![0; ring.variables().len()];
            exponents[x] = e as u64;
            terms.push((exponents, c));
        }
        factors.push(ring.from_terms(terms)?);
    }
    Ok(factors)
}

/// The coefficients of a polynomial in only the variable `x`, from the lowest power on, with the room
/// that they take, or an error when there would be more than 2^26 of them.
pub(crate) fn line(
    ring: &MPolyRing<Integers>,
    f: &MPoly<Integer>,
    x: usize,
    limits: &Limits,
) -> Result<(Vec<Integer>, Room)> {
    let degree = ring.degrees(f).map_or(Ok(0), |degrees| to_usize(degrees[x]))?;
    if degree >= LARGEST {
        return Err(Error::unsupported(
            "factoring a polynomial of degree 2^26 or more in one variable",
        ));
    }
    let room = limits.room((degree + 1) * size_of::<Integer>())?;
    let mut line = vec![Integer::ZERO; degree + 1];
    for (exponents, c) in ring.terms(f) {
        line[to_usize(exponents[x])?] = c.clone();
    }
    Ok((line, room))
}

/// The polynomial or its negative, whichever has a highest coefficient above 0.
pub(crate) fn positive(ring: &MPolyRing<Integers>, f: MPoly<Integer>) -> MPoly<Integer> {
    match f.coefficients().first() {
        Some(c) if c.is_negative() => ring.negate(&f),
        _ => f,
    }
}

/// An exponent as an index or a count, or an error on a machine whose indices are too short for it.
pub(crate) fn to_usize(e: u64) -> Result<usize> {
    usize::try_from(e)
        .map_err(|_| Error::unsupported("factoring a polynomial with such large exponents"))
}

/// The order of SymPy for factors: by the degree in the first variable, then by the exponent, then by the
/// coefficients as nested lists, from the highest power of the first variable down.
fn sympy_order(
    ring: &MPolyRing<Integers>,
    a: &(MPoly<Integer>, usize),
    b: &(MPoly<Integer>, usize),
) -> Ordering {
    let degree = |f| ring.degrees(f).map_or(0, |degrees| degrees[0]);
    let by_degree = degree(&a.0).cmp(&degree(&b.0));
    let count = ring.variables().len();
    by_degree.then(a.1.cmp(&b.1)).then_with(|| ring.compare_as_lists(&a.0, &b.0, count))
}

/// The terms of a polynomial in the order of `lex`, the highest one first.
type Rows<'a, E> = [(Vec<u64>, &'a E)];

impl<R: Ring<Element: Ord>> MPolyRing<R> {
    /// Compares two polynomials as Python compares the nested lists that SymPy keeps them in: the
    /// coefficients of the powers of the first variable from the highest one down, one pair after the
    /// other, and then the lengths. A coefficient is a list of the same kind in the next variables.
    ///
    /// Only the first `count` variables have lists. If there are more, the innermost coefficients are
    /// polynomials in the others, and those are compared by their numbers of terms and then term by term.
    ///
    /// The names of the variables don't count, so the polynomials may be from two rings with equally many.
    ///
    /// ```
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// use std::cmp::Ordering;
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// // [[1], []] and [[1, 0]]: the lists [1] and [1, 0] differ in their lengths.
    /// assert_eq!(ring.compare_as_lists(&x, &y, 2), Ordering::Less);
    /// // [1, 0] and [y]: the highest coefficients are 1 = y^0 and y^1.
    /// assert_eq!(ring.compare_as_lists(&x, &y, 1), Ordering::Less);
    /// ```
    pub fn compare_as_lists(
        &self,
        f: &MPoly<R::Element>,
        g: &MPoly<R::Element>,
        count: usize,
    ) -> Ordering {
        let rows = |f| {
            let mut rows: Vec<_> = self.terms(f).collect();
            rows.sort_by(|(a, _), (b, _)| b.cmp(a));
            rows
        };
        let count = count.min(self.variables().len());
        compare_lists(&rows(f), &rows(g), 0..count, &self.base().zero())
    }
}

/// The length of the list for variable `v`, and what isn't zero in it, by the place counted from 1.
fn list<'r, 'a, E>(rows: &'r Rows<'a, E>, v: usize) -> (u64, Vec<(u64, &'r Rows<'a, E>)>) {
    let length = rows.first().map_or(0, |(e, _)| e[v] + 1);
    let parts = rows.chunk_by(|(e, _), (f, _)| e[v] == f[v]);
    (length, parts.map(|part| (length - part[0].0[v], part)).collect())
}

/// Compares polynomials whose terms agree in all variables before `lists`. Those in `lists` have a list
/// each, and the later ones belong to the coefficients.
fn compare_lists<E: Ord + Clone>(
    a: &Rows<'_, E>,
    b: &Rows<'_, E>,
    lists: Range<usize>,
    zero: &E,
) -> Ordering {
    if lists.is_empty() {
        return compare_coefficients(a, b, lists.end, zero);
    }
    let both = [a, b].map(|rows| list(rows, lists.start));
    // Only places where at least one of the lists has something else than a zero can make a difference.
    let mut places: BTreeMap<u64, [&Rows<'_, E>; 2]> = BTreeMap::new();
    for (i, (_, parts)) in both.iter().enumerate() {
        parts.iter().for_each(|(place, part)| places.entry(*place).or_default()[i] = part);
    }
    let lengths = both.map(|(length, _)| length);
    let common = places.range(..=lengths[0].min(lengths[1]));
    let mut orders =
        common.map(|(_, [a, b])| compare_lists(a, b, lists.start + 1..lists.end, zero));
    orders.find(|order| order.is_ne()).unwrap_or_else(|| lengths[0].cmp(&lengths[1]))
}

/// Compares coefficients: numbers if there are no more variables than `count`, and else polynomials in
/// the others.
fn compare_coefficients<E: Ord + Clone>(
    a: &Rows<'_, E>,
    b: &Rows<'_, E>,
    count: usize,
    zero: &E,
) -> Ordering {
    if a.first().or(b.first()).is_some_and(|(e, _)| e.len() > count) {
        // The powers of the variables with lists have led to this place and don't belong to the coefficient.
        let term = |(e, c): &(Vec<u64>, &E)| (e[count..].to_vec(), (*c).clone());
        return a.len().cmp(&b.len()).then_with(|| a.iter().map(term).cmp(b.iter().map(term)));
    }
    match [a.first(), b.first()] {
        [Some((_, a)), Some((_, b))] => a.cmp(b),
        [Some((_, a)), None] => (*a).cmp(zero),
        [None, Some((_, b))] => zero.cmp(b),
        [None, None] => Ordering::Equal,
    }
}
