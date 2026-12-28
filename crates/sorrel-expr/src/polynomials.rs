//! Expressions as polynomials in several variables, and polynomials as expressions.
//!
//! What stands for a variable, and in which order the variables come, follows `_dict_from_expr_no_gens`,
//! `_dict_from_expr_if_gens` and `_sort_gens` in SymPy's `polys/polyutils.py`, and `decompose_power` in its
//! `core/exprtools.py` (Copyright 2006-2023 SymPy Development Team, BSD licence).

use crate::node::{Constant, Expr, Kind, Sum};
use crate::sum::Terms;
use crate::together::with_whole_exponent;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_mpoly::{MPoly, MPolyRing, Order};
use sorrel_ring::{QQ, Rationals, Ring};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Expressions as polynomials in the same variables, with fractions as coefficients.
///
/// A variable stands for something that can't be taken apart, such as `x`, `f(x)`, `sqrt(2)` or `2**x`.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_expr::{Expr, Polynomials};
/// let limits = Limits::none();
/// let f = Expr::read("(x + f(y))*(x - f(y))", &limits)?;
/// let polys = Polynomials::new(&[f], &[], &limits)?;
/// let names: Vec<_> = polys.generators().iter().map(Expr::to_string).collect();
/// assert_eq!(names, ["x", "f(y)"]);
/// assert_eq!(polys.ring().degrees(&polys.polys()[0]), Some(vec![2, 2]));
/// assert_eq!(polys.expression(&polys.polys()[0], &limits)?.to_string(), "x**2 - f(y)**2");
/// # Ok::<(), sorrel_base::Error>(())
/// ```
#[derive(Clone, Debug)]
pub struct Polynomials {
    generators: Vec<Expr>,
    /// How many of them were given. The others belong to the coefficients then.
    given: usize,
    ring: MPolyRing<Rationals>,
    polys: Vec<MPoly<Fraction>>,
}

/// A product of powers of generators, which are given by their numbers.
type Monomial = Vec<(usize, u64)>;

/// Finds the generators while it reads the terms.
struct Reader<'a> {
    /// The generators that somebody asked for.
    given: &'a [Expr],
    generators: Vec<Expr>,
    places: HashMap<Expr, usize>,
}

/// How SymPy sorts generators: x, y and z come first, then p to w, then a to o, then everything else. A
/// number at the end counts as a number, so x2 comes before x10.
fn sort_key(generator: &Expr) -> (usize, String, Integer) {
    let text = generator.to_string();
    let name = text.trim_end_matches(|c: char| c.is_ascii_digit());
    let index = text[name.len()..].parse().unwrap_or(Integer::ZERO);
    let place = "xyzpqrstuvwabcdefghijklmno".find(name).filter(|_| name.len() == 1);
    (place.unwrap_or(usize::MAX), name.to_owned(), index)
}

impl Reader<'_> {
    /// The number of a generator. One that isn't there yet is added.
    fn place(&mut self, generator: Expr) -> usize {
        let next = self.generators.len();
        let place = *self.places.entry(generator.clone()).or_insert(next);
        if place == next {
            self.generators.push(generator);
        }
        place
    }

    /// The terms with their numbers.
    fn terms(&mut self, e: &Expr) -> Result<Vec<(Monomial, Fraction)>> {
        let Kind::Sum(sum) = e.kind() else {
            let (number, factors) = e.split_number();
            return Ok(vec![(self.monomial(factors)?, number)]);
        };
        let mut terms = Vec::with_capacity(sum.terms.len() + 1);
        for (term, number) in &sum.terms {
            terms.push((self.monomial(term.split_number().1)?, number.clone()));
        }
        terms.push((Monomial::new(), sum.number.clone()));
        Ok(terms)
    }

    fn monomial(&mut self, factors: &[Expr]) -> Result<Monomial> {
        factors.iter().map(|factor| self.power(factor)).collect()
    }

    /// A factor as a power of a generator.
    fn power(&mut self, factor: &Expr) -> Result<(usize, u64)> {
        if *factor == Expr::constant(Constant::I) {
            return Err(Error::unsupported("polynomials with I in their coefficients"));
        }
        let (mut base, mut exponent) = with_whole_exponent(factor, &Limits::none())?;
        if exponent.is_negative() {
            base = base.power(&Expr::integer(-1), &Limits::none())?;
            exponent = -exponent;
        }
        if !self.given.is_empty() && !self.given.contains(&base) {
            self.check_coefficient(factor, &base)?;
        }
        let exponent =
            exponent.to_u64().ok_or_else(|| Error::unsupported("exponents from 2^63 on"))?;
        Ok((self.place(base), exponent))
    }

    /// Refuses what can't be in a coefficient, when somebody has said what the generators are.
    fn check_coefficient(&self, factor: &Expr, base: &Expr) -> Result<()> {
        if self.given.iter().any(|generator| factor.contains(generator)) {
            let why = format!("{factor} contains an element of the set of generators");
            return Err(Error::invalid(why));
        }
        let is_root = |e: &Expr| matches!(e.kind(), Kind::Power(..)) && e.symbols().is_empty();
        let is_quotient =
            matches!(base.kind(), Kind::Power(_, exponent) if exponent.is_integer_value(-1));
        if is_root(base) || is_quotient {
            return Err(Error::unsupported(format!(
                "polynomials with {factor} in their coefficients"
            )));
        }
        Ok(())
    }
}

/// Refuses coefficients such as x + sqrt(x), whose parts depend on each other.
fn check_coefficients(generators: &[Expr]) -> Result<()> {
    let mut before = BTreeSet::new();
    for generator in generators {
        let mut symbols = generator.symbols();
        if !before.is_disjoint(&symbols) {
            let what =
                format!("polynomials with {generator} and its symbols in their coefficients");
            return Err(Error::unsupported(what));
        }
        before.append(&mut symbols);
    }
    Ok(())
}

/// Different names for variables that stand for these generators: their texts. Two symbols may have the same
/// name, so what a variable stands for is told by its place and not by its name.
///
/// ```
/// use sorrel_expr::{Expr, Facts, variable_names};
/// let x = [Expr::symbol("x"), Expr::symbol_with("x", Facts::new(&[("real", true)])?)];
/// assert_eq!(variable_names(&x), ["x", "x'"]);
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn variable_names(generators: &[Expr]) -> Vec<String> {
    let mut names: Vec<String> = Vec::with_capacity(generators.len());
    for generator in generators {
        let mut name = generator.to_string();
        while names.contains(&name) {
            name.push('\'');
        }
        names.push(name);
    }
    names
}

fn ring_of(generators: &[Expr]) -> Result<MPolyRing<Rationals>> {
    MPolyRing::new(QQ, variable_names(generators), Order::Lex)
}

/// The polynomial with these terms, where the generator i is in the place `places[i]`.
fn assemble(
    ring: &MPolyRing<Rationals>,
    terms: Vec<(Monomial, Fraction)>,
    places: &[usize],
    limits: &Limits,
) -> Result<MPoly<Fraction>> {
    let _room = limits.room(terms.len().saturating_mul(places.len()).saturating_mul(8))?;
    let dense = |(monomial, number): (Monomial, Fraction)| {
        let mut exponents = vec![0; places.len()];
        monomial.into_iter().for_each(|(i, e)| exponents[places[i]] += e);
        (exponents, number)
    };
    ring.from_terms(terms.into_iter().map(dense))
}

impl Polynomials {
    /// Multiplies the expressions out, and reads them as polynomials.
    ///
    /// Without given generators, whatever isn't a number becomes one, and they come in SymPy's order. With
    /// them, everything else belongs to the coefficients. Its generators stand behind the given ones.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Expr, Polynomials};
    /// let limits = Limits::none();
    /// let f = Expr::read("a*x**2 + b", &limits)?;
    /// let polys = Polynomials::new(&[f], &[Expr::symbol("b")], &limits)?;
    /// let names: Vec<_> = polys.generators().iter().map(Expr::to_string).collect();
    /// assert_eq!(names, ["b", "x", "a"]);
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn new(exprs: &[Expr], given: &[Expr], limits: &Limits) -> Result<Polynomials> {
        let exprs = exprs.iter().map(|e| e.expand(limits)).collect::<Result<Vec<_>>>()?;
        Polynomials::from_expanded(&exprs, given, limits)
    }

    /// The same without multiplying out first. A sum in a product becomes a generator then.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Expr, Polynomials};
    /// let limits = Limits::none();
    /// let f = Expr::read("(x + 1)**2", &limits)?;
    /// let polys = Polynomials::from_expanded(&[f], &[], &limits)?;
    /// assert_eq!(polys.generators()[0].to_string(), "x + 1");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn from_expanded(exprs: &[Expr], given: &[Expr], limits: &Limits) -> Result<Polynomials> {
        let mut reader = Reader { given, generators: Vec::new(), places: HashMap::new() };
        for generator in given {
            reader.place(generator.clone());
        }
        if reader.generators.len() < given.len() {
            return Err(Error::invalid("a generator is given twice"));
        }
        let terms = exprs.iter().map(|e| reader.terms(e)).collect::<Result<Vec<_>>>()?;
        let mut order: Vec<usize> = (0..reader.generators.len()).collect();
        order[given.len()..].sort_by_cached_key(|&i| sort_key(&reader.generators[i]));
        let generators: Vec<Expr> = order.iter().map(|&i| reader.generators[i].clone()).collect();
        if !given.is_empty() {
            check_coefficients(&generators[given.len()..])?;
        }
        let mut places = vec![0; order.len()];
        order.iter().enumerate().for_each(|(place, &i)| places[i] = place);
        let ring = ring_of(&generators)?;
        let polys = terms.into_iter().map(|terms| assemble(&ring, terms, &places, limits));
        let polys = polys.collect::<Result<_>>()?;
        Ok(Polynomials { generators, given: given.len(), ring, polys })
    }

    /// A polynomial whose terms are known: the exponents of all generators, and the numbers. The first
    /// `given` generators are the ones that somebody asked for, and 0 stands for all of them.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Expr, Polynomials};
    /// use sorrel_int::Fraction;
    /// let generators = ["x", "y"].map(Expr::symbol);
    /// let terms = [(vec![2, 1], Fraction::ONE), (vec![0, 0], Fraction::from(-3))];
    /// let f = Polynomials::from_terms(&generators, 0, terms)?;
    /// let text = f.expression(&f.polys()[0], &Limits::none())?.to_string();
    /// assert_eq!(text, "x**2*y - 3");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn from_terms(
        generators: &[Expr],
        given: usize,
        terms: impl IntoIterator<Item = (Vec<u64>, Fraction)>,
    ) -> Result<Polynomials> {
        let ring = ring_of(generators)?;
        let polys = vec![ring.from_terms(terms)?];
        Ok(Polynomials { generators: generators.to_vec(), given, ring, polys })
    }

    /// What the variables stand for.
    pub fn generators(&self) -> &[Expr] {
        &self.generators
    }

    /// The generators that don't belong to the coefficients: the given ones, or all if none were given.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Expr, Polynomials};
    /// let (x, a) = (Expr::symbol("x"), Expr::symbol("a"));
    /// let f = [a.times(&x)?];
    /// assert_eq!(Polynomials::new(&f, &[], &Limits::none())?.variables(), [x.clone(), a]);
    /// assert_eq!(Polynomials::new(&f, &[x.clone()], &Limits::none())?.variables(), [x]);
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn variables(&self) -> &[Expr] {
        &self.generators[..if self.given == 0 { self.generators.len() } else { self.given }]
    }

    /// The ring that the polynomials are from.
    pub fn ring(&self) -> &MPolyRing<Rationals> {
        &self.ring
    }

    /// The polynomials, in the order of the expressions.
    pub fn polys(&self) -> &[MPoly<Fraction>] {
        &self.polys
    }

    /// Another polynomial from the same ring, with the same generators.
    pub(crate) fn with(&self, f: MPoly<Fraction>) -> Polynomials {
        let (generators, ring) = (self.generators.clone(), self.ring.clone());
        Polynomials { generators, given: self.given, ring, polys: vec![f] }
    }

    /// The coefficient of each product of powers of the given generators, by their exponents.
    pub(crate) fn coefficients(
        &self,
        f: &MPoly<Fraction>,
    ) -> Result<BTreeMap<Vec<u64>, MPoly<Fraction>>> {
        let mut parts: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for (mut exponents, number) in self.ring.terms(f) {
            let mut own = vec![0; exponents.len()];
            own[..self.given].swap_with_slice(&mut exponents[..self.given]);
            parts.entry(own).or_default().push((exponents, number.clone()));
        }
        let parts = parts.into_iter();
        parts.map(|(own, terms)| Ok((own, self.ring.from_terms(terms)?))).collect()
    }

    /// The expression that a polynomial from this ring stands for. If generators were given, the sum has
    /// one term for each product of their powers.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Expr, Polynomials};
    /// let limits = Limits::none();
    /// let f = Expr::read("a*x**2 + 2*x**2 + a*x + 1", &limits)?;
    /// let polys = Polynomials::new(&[f], &[Expr::symbol("x")], &limits)?;
    /// let text = polys.expression(&polys.polys()[0], &limits)?.to_string();
    /// assert_eq!(text, "a*x + x**2*(a + 2) + 1");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn expression(&self, f: &MPoly<Fraction>, limits: &Limits) -> Result<Expr> {
        let flat = |f: &MPoly<Fraction>| to_expression(&self.ring, f, &self.generators, limits);
        if self.given == 0 || self.given == self.generators.len() {
            return flat(f);
        }
        let mut terms = Vec::new();
        for (exponents, coefficient) in self.coefficients(f)? {
            let powers = self.ring.from_terms([(exponents, Fraction::ONE)])?;
            terms.push(flat(&coefficient)?.times(&flat(&powers)?)?);
        }
        Expr::sum(&terms)
    }
}

/// Powers of generators, each of which is made only once.
struct Powers<'a> {
    generators: &'a [Expr],
    made: HashMap<(usize, u64), Expr>,
}

impl Powers<'_> {
    fn get(&mut self, i: usize, exponent: u64, limits: &Limits) -> Result<Expr> {
        if let Some(power) = self.made.get(&(i, exponent)) {
            return Ok(power.clone());
        }
        let power = self.generators[i].power(&Expr::integer(exponent), limits)?;
        self.made.insert((i, exponent), power.clone());
        Ok(power)
    }
}

/// The expression for a polynomial with these expressions in the places of its variables.
fn to_expression(
    ring: &MPolyRing<Rationals>,
    f: &MPoly<Fraction>,
    generators: &[Expr],
    limits: &Limits,
) -> Result<Expr> {
    // The factors of a product stand in the order of their bases, and products of different symbols or
    // functions are in their simple form already.
    let mut order: Vec<usize> = (0..generators.len()).collect();
    order.sort_by_key(|&i| &generators[i]);
    let is_simple = |e: &Expr| matches!(e.kind(), Kind::Symbol(_) | Kind::Function(..));
    let are_simple = generators.iter().all(is_simple);
    let mut powers = Powers { generators, made: HashMap::new() };
    let mut terms = Terms::default();
    for (count, (exponents, number)) in ring.terms(f).enumerate() {
        if count % 1024 == 0 {
            limits.check()?;
        }
        let factors = order.iter().filter(|&&i| exponents[i] > 0);
        let factors = factors.map(|&i| powers.get(i, exponents[i], limits));
        let factors = factors.collect::<Result<Vec<_>>>()?;
        let product = match are_simple {
            true => Expr::from_factors(factors)?,
            false => Expr::product(&factors, limits)?,
        };
        terms.add(&product, number)?;
    }
    terms.finish()
}

/// With more symbols than this, the exponents of the terms take too much room.
const MOST_SYMBOLS: usize = 64;

/// What an expression is as a polynomial in symbols.
struct Shape {
    /// The degree is at most this.
    degree: u64,
    /// Whether there is nothing to multiply out.
    is_expanded: bool,
}

/// The shape, if there is nothing but sums, products and whole powers of symbols and numbers.
fn shape(e: &Expr) -> Option<Shape> {
    let mut whole = Shape { degree: 0, is_expanded: true };
    match e.kind() {
        Kind::Number(_) => {}
        Kind::Symbol(_) => whole.degree = 1,
        Kind::Sum(sum) => {
            for (term, _) in &sum.terms {
                let term = shape(term)?;
                whole.degree = whole.degree.max(term.degree);
                whole.is_expanded &= term.is_expanded;
            }
        }
        Kind::Product(product) => {
            for factor in &product.factors {
                let part = shape(factor)?;
                whole.degree = whole.degree.checked_add(part.degree)?;
                whole.is_expanded &= part.is_expanded && !factor.is_sum();
            }
        }
        Kind::Power(base, exponent) => {
            let times = exponent.as_number()?.to_integer()?.to_u64()?;
            whole.degree = shape(base)?.degree.checked_mul(times)?;
            whole.is_expanded = !base.is_sum();
        }
        Kind::Constant(_) | Kind::Function(..) => return None,
    }
    Some(whole).filter(|whole| whole.degree < 1 << 62)
}

/// Computes the values of expressions that are polynomials in symbols.
struct Evaluation<'a> {
    ring: MPolyRing<Rationals>,
    places: HashMap<Expr, usize>,
    limits: &'a Limits,
}

impl Evaluation<'_> {
    /// Takes the powers of symbols out of a product. The factors that have sums are left over.
    fn split<'e>(&self, factors: &'e [Expr]) -> (Vec<u64>, Vec<&'e Expr>) {
        let (mut exponents, mut others) = (vec![0; self.places.len()], Vec::new());
        for factor in factors {
            let (base, exponent) = factor.split_power();
            match self.places.get(base) {
                Some(&place) => exponents[place] = exponent.map_or(1, whole),
                None => others.push(factor),
            }
        }
        (exponents, others)
    }

    fn value(&self, e: &Expr) -> Result<MPoly<Fraction>> {
        self.limits.check()?;
        match e.kind() {
            Kind::Sum(sum) => self.sum(sum),
            Kind::Power(base, exponent) if base.is_sum() => {
                self.ring.power_within(&self.value(base)?, whole(exponent), self.limits)
            }
            _ => {
                let (number, factors) = e.split_number();
                self.product(&number, self.split(factors))
            }
        }
    }

    fn product(
        &self,
        number: &Fraction,
        (exponents, others): (Vec<u64>, Vec<&Expr>),
    ) -> Result<MPoly<Fraction>> {
        let start = self.ring.from_terms([(exponents, number.clone())])?;
        others.into_iter().try_fold(start, |product, other| {
            self.ring.multiply(&product, &self.value(other)?, self.limits)
        })
    }

    fn sum(&self, sum: &Sum) -> Result<MPoly<Fraction>> {
        let mut plain = vec![(vec![0; self.places.len()], sum.number.clone())];
        let mut parts = Vec::new();
        for (term, number) in &sum.terms {
            let (exponents, others) = self.split(term.split_number().1);
            if others.is_empty() {
                plain.push((exponents, number.clone()));
            } else {
                parts.push(self.product(number, (exponents, others))?);
            }
        }
        parts.push(self.ring.from_terms(plain)?);
        // Adding them in pairs takes far fewer steps than adding one after the other.
        while parts.len() > 1 {
            self.limits.check()?;
            let add = |pair: &[MPoly<Fraction>]| {
                pair.iter().skip(1).fold(pair[0].clone(), |a, b| self.ring.add(&a, b))
            };
            parts = parts.chunks(2).map(add).collect();
        }
        Ok(parts.swap_remove(0))
    }
}

/// An exponent that `shape` has seen.
fn whole(exponent: &Expr) -> u64 {
    exponent.as_number().and_then(|n| n.to_integer()?.to_u64()).unwrap_or(0)
}

/// Multiplies a polynomial in a few symbols out. For everything else the answer is `None`.
pub(crate) fn expand_polynomial(e: &Expr, limits: &Limits) -> Result<Option<Expr>> {
    let Some(shape) = shape(e) else { return Ok(None) };
    if shape.is_expanded {
        return Ok(Some(e.clone()));
    }
    let symbols: Vec<Expr> = e.symbols().into_iter().collect();
    if symbols.len() > MOST_SYMBOLS {
        return Ok(None);
    }
    let places = symbols.iter().cloned().zip(0..).collect();
    let evaluation = Evaluation { ring: ring_of(&symbols)?, places, limits };
    let value = evaluation.value(e)?;
    to_expression(&evaluation.ring, &value, &symbols, limits).map(Some)
}
