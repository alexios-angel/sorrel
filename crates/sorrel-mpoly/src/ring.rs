//! The ring of polynomials in several variables over another ring.

use crate::Multivariate;
use crate::order::{Order, total};
use crate::packing::{Packed, Packing};
use sorrel_base::{Error, Limits, Result, unlimited};
use sorrel_int::Integer;
use sorrel_matrix::Entries;
use sorrel_ring::{Domain, Ring, sum_text};
use std::borrow::Cow;
use std::cmp::Ordering;
use std::sync::Arc;

/// A polynomial in several variables: its terms from the highest one down, without zeros. What can be done
/// with it is a method of its ring.
///
/// The exponents of a term are packed into as few words as all terms of the polynomial allow, so equal
/// polynomials look the same.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct MPoly<E> {
    /// How many words each monomial takes.
    pub(crate) words: usize,
    pub(crate) monomials: Vec<u64>,
    pub(crate) coefficients: Vec<E>,
}

impl<E> MPoly<E> {
    /// How many terms there are.
    #[must_use]
    pub fn len(&self) -> usize {
        self.coefficients.len()
    }

    /// Whether there are no terms, which makes this 0.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.coefficients.is_empty()
    }

    /// The coefficients of the terms, that of the highest one first.
    #[must_use]
    pub fn coefficients(&self) -> &[E] {
        &self.coefficients
    }

    /// No terms yet, but room for so many.
    pub(crate) fn with_room(words: usize, count: usize) -> MPoly<E> {
        let monomials = Vec::with_capacity(count * words);
        MPoly { words, monomials, coefficients: Vec::with_capacity(count) }
    }

    /// Appends a term, which has to be lower than all others.
    pub(crate) fn push(&mut self, monomial: &[u64], coefficient: E) {
        self.monomials.extend_from_slice(monomial);
        self.coefficients.push(coefficient);
    }
}

/// The polynomials in several variables over a ring.
///
/// ```
/// use sorrel_mpoly::{MPolyRing, Order};
/// use sorrel_ring::{Ring, ZZ};
/// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
/// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
/// let square = ring.power(&ring.sub(&x, &y), 2);
/// assert_eq!(ring.text(&square), "x**2 - 2*x*y + y**2");
/// ```
#[derive(Clone, PartialEq, Debug)]
pub struct MPolyRing<R> {
    base: R,
    variables: Arc<[String]>,
    order: Order,
}

impl<R: Ring> MPolyRing<R> {
    /// The polynomials in variables with these names, or an error if two of them are equal.
    pub fn new(
        base: R,
        variables: impl IntoIterator<Item = impl Into<String>>,
        order: Order,
    ) -> Result<MPolyRing<R>> {
        let variables: Arc<[String]> = variables.into_iter().map(Into::into).collect();
        for (i, name) in variables.iter().enumerate() {
            if variables[..i].contains(name) {
                return Err(Error::invalid(format!("there are two variables {name}")));
            }
        }
        Ok(MPolyRing { base, variables, order })
    }

    /// The ring of the coefficients.
    #[inline]
    pub fn base(&self) -> &R {
        &self.base
    }

    /// The names of the variables.
    pub fn variables(&self) -> &[String] {
        &self.variables
    }

    /// The order of the terms.
    pub fn order(&self) -> Order {
        self.order
    }

    /// The same variables over another ring.
    pub fn with_base<S>(&self, base: S) -> MPolyRing<S> {
        MPolyRing { base, variables: Arc::clone(&self.variables), order: self.order }
    }

    /// One of the variables, as a polynomial, or an error if there are not so many.
    pub fn generator(&self, i: usize) -> Result<MPoly<R::Element>> {
        let mut exponents = vec![0; self.variables.len()];
        *exponents.get_mut(i).ok_or_else(|| self.no_variable(i))? = 1;
        self.from_terms([(exponents, self.base.one())])
    }

    /// The error for a variable that isn't there.
    pub(crate) fn no_variable(&self, i: usize) -> Error {
        Error::invalid(format!("there is no variable {i} among {}", self.variables.len()))
    }

    /// The constant polynomial.
    pub fn constant(&self, a: R::Element) -> MPoly<R::Element> {
        let packing = self.packing(0);
        let is_zero = self.base.is_zero(&a);
        let monomials = vec![0; if is_zero { 0 } else { packing.words() }];
        let coefficients = if is_zero { Vec::new() } else { vec![a] };
        MPoly { words: packing.words(), monomials, coefficients }
    }

    /// The polynomial with these terms, which may come in any order. Terms with the same exponents are
    /// added. It is an error when a term has too many exponents or too few, or when its degree is 2^63
    /// or more.
    ///
    /// ```
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([0, 1], 3.into()), ([2, 0], 1.into()), ([0, 1], 4.into())]);
    /// assert_eq!(ring.text(&f.unwrap()), "x**2 + 7*y");
    /// assert!(ring.from_terms([([1], 1.into())]).is_err());
    /// ```
    #[allow(clippy::wrong_self_convention)] // The ring is needed to know what the exponents stand for.
    pub fn from_terms(
        &self,
        terms: impl IntoIterator<Item = (impl AsRef<[u64]>, R::Element)>,
    ) -> Result<MPoly<R::Element>> {
        let (mut fields, mut coefficients) = (Vec::new(), Vec::new());
        for (exponents, coefficient) in terms {
            let start = fields.len();
            fields.extend_from_slice(exponents.as_ref());
            if fields.len() - start != self.variables.len() {
                let [has, needs] = [fields.len() - start, self.variables.len()];
                let why = format!("a term has {has} exponents, and there are {needs} variables");
                return Err(Error::invalid(why));
            }
            if total(&fields[start..]) >= 1 << 63 {
                return Err(too_large());
            }
            // Without variables there is still one field, which is always 0.
            fields.resize(start + self.fields(), 0);
            self.order.to_fields(&mut fields[start..]);
            coefficients.push(coefficient);
        }
        let packing = Packing::for_number(self.fields(), fields.iter().fold(0, |all, e| all | e))?;
        let mut monomials = Vec::with_capacity(coefficients.len() * packing.words());
        fields.chunks_exact(self.fields()).for_each(|fields| packing.pack(fields, &mut monomials));
        Ok(self.collect(packing, &monomials, coefficients))
    }

    /// The terms from the highest one down: their exponents, one for each variable, and their
    /// coefficients.
    ///
    /// ```
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([0, 1], 3.into()), ([2, 0], 1.into())]).unwrap();
    /// let degrees: Vec<u64> = ring.terms(&f).map(|(exponents, _)| exponents.iter().sum()).collect();
    /// assert_eq!(degrees, [2, 1]);
    /// ```
    pub fn terms<'a>(
        &self,
        f: &'a MPoly<R::Element>,
    ) -> impl DoubleEndedIterator<Item = (Vec<u64>, &'a R::Element)> + ExactSizeIterator {
        let (packing, count, order) = (self.packing_of(f), self.variables.len(), self.order);
        f.monomials.chunks_exact(f.words).zip(&f.coefficients).map(
            move |(monomial, coefficient)| {
                let mut exponents = vec![0; count.max(1)];
                packing.unpack(monomial, &mut exponents);
                order.to_exponents(&mut exponents);
                exponents.truncate(count);
                (exponents, coefficient)
            },
        )
    }

    /// How many fields a monomial has: one for each variable, but at least one.
    pub(crate) fn fields(&self) -> usize {
        self.variables.len().max(1)
    }

    /// The packing of a polynomial's monomials.
    pub(crate) fn packing_of(&self, f: &MPoly<R::Element>) -> Packing {
        Packing::with_words(self.fields(), f.words)
    }

    /// The smallest packing for a number that is known to fit.
    fn packing(&self, largest: u64) -> Packing {
        unlimited(Packing::for_number(self.fields(), largest))
    }

    /// The polynomial with these terms, which are sorted and not zero. This checks the degrees, which only
    /// the widest packing has to, and takes the narrowest packing.
    pub(crate) fn assemble(
        &self,
        packing: Packing,
        monomials: Vec<u64>,
        coefficients: Vec<R::Element>,
    ) -> Result<MPoly<R::Element>> {
        let f = MPoly { words: packing.words(), monomials, coefficients };
        if packing.is_widest() && self.terms(&f).any(|(exponents, _)| total(&exponents) >> 63 != 0)
        {
            return Err(too_large());
        }
        Ok(self.narrow(f))
    }

    /// Whether this quotient of two monomials, in which no field is below zero, is a monomial.
    pub(crate) fn is_monomial<K: Packed>(&self, packing: &Packing, quotient: &K) -> bool {
        if self.order == Order::Lex {
            return true;
        }
        let (mut words, mut fields) = (Vec::new(), vec![0; self.fields()]);
        quotient.write(&mut words);
        packing.unpack(&words, &mut fields);
        self.order.is_monomial(&fields)
    }

    /// The same polynomial in the narrowest packing, which is the only one that is allowed outside.
    pub(crate) fn narrow(&self, f: MPoly<R::Element>) -> MPoly<R::Element> {
        if f.words == self.packing(0).words() {
            return f;
        }
        let packing = self.packing_of(&f);
        let largest = packing.largest(&f.monomials).into_iter().max().unwrap_or(0);
        let narrow = self.packing(largest);
        if narrow == packing {
            return f;
        }
        let monomials = packing.repack(&f.monomials, &narrow);
        MPoly { words: narrow.words(), monomials, coefficients: f.coefficients }
    }

    /// The monomials in a packing that has room for them.
    pub(crate) fn repacked<'a>(&self, f: &'a MPoly<R::Element>, to: &Packing) -> Cow<'a, [u64]> {
        if f.words == to.words() {
            return Cow::Borrowed(&f.monomials);
        }
        Cow::Owned(self.packing_of(f).repack(&f.monomials, to))
    }

    /// Sorts terms and adds those with the same monomial.
    pub(crate) fn collect(
        &self,
        packing: Packing,
        monomials: &[u64],
        coefficients: Vec<R::Element>,
    ) -> MPoly<R::Element> {
        let words = packing.words();
        let mut terms: Vec<_> = monomials.chunks_exact(words).zip(coefficients).collect();
        if !terms.is_sorted_by(|a, b| a.0 > b.0) {
            terms.sort_unstable_by(|a, b| b.0.cmp(a.0));
        }
        let mut f: MPoly<R::Element> = MPoly::with_room(words, terms.len());
        for (monomial, coefficient) in terms {
            match f.coefficients.last_mut() {
                Some(last) if f.monomials.ends_with(monomial) => {
                    self.base.add_to(last, &coefficient)
                }
                _ => f.push(monomial, coefficient),
            }
        }
        self.narrow(self.without_zeros(f))
    }

    /// Takes out terms whose coefficient is 0.
    pub(crate) fn without_zeros(&self, f: MPoly<R::Element>) -> MPoly<R::Element> {
        if !f.coefficients.iter().any(|c| self.base.is_zero(c)) {
            return f;
        }
        let mut out = MPoly::with_room(f.words, f.len());
        for (monomial, coefficient) in f.monomials.chunks_exact(f.words).zip(f.coefficients) {
            if !self.base.is_zero(&coefficient) {
                out.push(monomial, coefficient);
            }
        }
        out
    }

    /// Joins the terms of two polynomials, where `both` gives the coefficient of a monomial that both have.
    fn join(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        both: impl Fn(&R::Element, &R::Element) -> R::Element,
        only_b: impl Fn(&R::Element) -> R::Element,
    ) -> MPoly<R::Element> {
        let words = a.words.max(b.words);
        let packing = Packing::with_words(self.fields(), words);
        let (keys_a, keys_b) = (self.repacked(a, &packing), self.repacked(b, &packing));
        let mut sum = MPoly::with_room(words, a.len() + b.len());
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            let (key_a, key_b) = (&keys_a[i * words..][..words], &keys_b[j * words..][..words]);
            let order = key_a.cmp(key_b);
            match order {
                Ordering::Greater => sum.push(key_a, a.coefficients[i].clone()),
                Ordering::Less => sum.push(key_b, only_b(&b.coefficients[j])),
                Ordering::Equal => sum.push(key_a, both(&a.coefficients[i], &b.coefficients[j])),
            }
            i += usize::from(order.is_ge());
            j += usize::from(order.is_le());
        }
        sum.monomials.extend_from_slice(&keys_a[i * words..]);
        sum.coefficients.extend_from_slice(&a.coefficients[i..]);
        sum.monomials.extend_from_slice(&keys_b[j * words..]);
        sum.coefficients.extend(b.coefficients[j..].iter().map(only_b));
        self.narrow(self.without_zeros(sum))
    }
}

/// The error for a degree that is too large to be kept in a word.
pub(crate) fn too_large() -> Error {
    Error::unsupported("exponents from 2^63 on")
}

/// [`Ring::mul`] and [`Ring::power`] can't give an error, so they panic when a degree gets as large as
/// 2^63. [`Ring::mul_within`] and [`Ring::power_within`] give one.
impl<R: Multivariate> Ring for MPolyRing<R> {
    type Element = MPoly<R::Element>;

    fn zero(&self) -> Self::Element {
        self.constant(self.base.zero())
    }
    fn one(&self) -> Self::Element {
        self.constant(self.base.one())
    }
    fn integer(&self, n: &Integer) -> Self::Element {
        self.constant(self.base.integer(n))
    }
    fn is_zero(&self, a: &Self::Element) -> bool {
        a.is_empty()
    }
    fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        self.join(a, b, |a, b| self.base.add(a, b), Clone::clone)
    }
    fn sub(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        self.join(a, b, |a, b| self.base.sub(a, b), |b| self.base.negate(b))
    }
    fn negate(&self, a: &Self::Element) -> Self::Element {
        let coefficients = a.coefficients.iter().map(|c| self.base.negate(c)).collect();
        MPoly { words: a.words, monomials: a.monomials.clone(), coefficients }
    }
    fn mul(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        unlimited(self.multiply(a, b, &Limits::none()))
    }
    fn divide(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        self.divide_exactly(a, b, &Limits::none())
    }
    fn mul_within(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        limits: &Limits,
    ) -> Result<Self::Element> {
        self.multiply(a, b, limits)
    }
    fn divide_within(
        &self,
        a: &Self::Element,
        b: &Self::Element,
        limits: &Limits,
    ) -> Result<Self::Element> {
        self.divide_exactly(a, b, limits)
    }
    fn power_within(
        &self,
        a: &Self::Element,
        exponent: u64,
        limits: &Limits,
    ) -> Result<Self::Element> {
        R::power_poly(self, a, exponent, limits)
    }
    fn characteristic(&self) -> Integer {
        self.base.characteristic()
    }
    fn size(&self) -> Integer {
        match self.variables.is_empty() {
            true => self.base.size(),
            // Only a ring in which 1 is 0 leaves nothing but the polynomial 0.
            false => Integer::from(self.base.is_zero(&self.base.one())),
        }
    }
    fn text(&self, a: &Self::Element) -> String {
        sum_text(self.terms(a).map(|(exponents, coefficient)| {
            (self.base.text(coefficient), self.monomial_text(&exponents))
        }))
    }
}

impl<R: Multivariate> MPolyRing<R> {
    /// A product of powers as Python code, or nothing for the monomial 1.
    pub fn monomial_text(&self, exponents: &[u64]) -> String {
        let powers = self.variables.iter().zip(exponents).filter(|(_, e)| **e > 0);
        let text = |(name, e): (&String, &u64)| match e {
            1 => name.clone(),
            _ => format!("{name}**{e}"),
        };
        powers.map(text).collect::<Vec<_>>().join("*")
    }
}

impl<R: Domain + Multivariate> Domain for MPolyRing<R> {}
impl<R: Multivariate> Entries for MPolyRing<R> {}
