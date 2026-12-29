//! How a number gets from one ring to another. No other file decides that.
//!
//! | From | To | |
//! |---|---|---|
//! | integers | every ring | by itself |
//! | GF(p) | GF(p) on a GPU | by itself |
//! | GF(p), also on a GPU | GF(p^k) | by itself |
//! | any ring R | R\[x\] | by itself |
//! | R\[x\] | S\[x\], S\[x, y\] | as R gets to S |
//! | R\[x, z\] | S\[x, y, z\], if it has the same order of terms | as R gets to S |
//! | integers, fractions | expressions | by itself |
//! | fractions | rings in which the denominator has an inverse | on request |
//! | integers mod n | rings in which n is 0, and the integers | on request |
//! | R\[x\], if the polynomial is a constant | R | on request |
//! | R\[x, y\] | rings that have all variables of the polynomial | on request |
//! | polynomials over GF(p) | GF(p^k) | on request |
//!
//! "By itself" means that a sum of both is in the second ring. "On request" means that somebody has to
//! write the ring and the number in brackets.

use crate::rings::{
    AnyMatrix, AnyRing, Element, Listed, MatrixOver, Value, Variables, each, each_poly,
    each_several,
};
use sorrel_base::{Error, Limits, Result};
use sorrel_expr::Expr;
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_int::{Fraction, Integer};
use sorrel_mpoly::{MPoly, MPolyRing, Multivariate, Order};
use sorrel_opencl::OnGpu;
use sorrel_poly::{Coefficients, Poly, PolyRing};
use sorrel_ring::{
    Field, Integers, LongPrimeField, LongResiduesModN, PrimeField, QQ, Rationals, ResiduesModN,
    Ring, ZZ,
};
use std::sync::Arc;

/// Which numbers a ring has.
#[derive(Clone, PartialEq)]
pub enum Kind {
    Integers,
    Rationals,
    /// The numbers modulo this one.
    Residues(Integer),
    /// The field with this many elements, a prime number.
    Prime(Integer),
    /// The same one, with a GPU for its matrices.
    OnGpu(Integer),
    /// A larger field of this characteristic.
    Extension(Integer),
}

/// Whether the numbers of one ring get into another ring by themselves.
fn goes_by_itself(from: &Kind, to: &Kind) -> bool {
    match (from, to) {
        (Kind::Integers, _) => true,
        (Kind::Prime(p), Kind::OnGpu(q) | Kind::Extension(q)) => p == q,
        (Kind::OnGpu(p), Kind::Extension(q)) => p == q,
        _ => false,
    }
}

impl Variables {
    /// The names as Python writes them, with commas between them.
    fn names(&self) -> String {
        let names: &[String] = match self {
            Variables::None => &[],
            Variables::One(x) => std::slice::from_ref(x),
            Variables::Several(names, _) => names,
        };
        let names: Vec<String> = names.iter().map(|name| format!("{name:?}")).collect();
        // A single name with a comma makes a ring in several variables, too.
        let is_single = names.len() == 1 && matches!(self, Variables::Several(..));
        names.join(", ") + if is_single { "," } else { "" }
    }

    /// The polynomials in these variables over a ring, as Python code.
    pub fn code(&self, base: &str) -> String {
        match self {
            Variables::None => base.into(),
            Variables::Several(_, order) if *order != Order::Lex => {
                format!("{base}.poly_ring({}, order={:?})", self.names(), order_name(*order))
            }
            _ => format!("{base}[{}]", self.names()),
        }
    }

    /// Whether every polynomial in these variables is one in the others, with its terms in the same order.
    fn are_in(&self, others: &Variables) -> bool {
        match (self, others) {
            (Variables::None, _) => true,
            (Variables::Several(own, order), Variables::Several(names, other)) => {
                let mut names = names.iter();
                order == other && own.iter().all(|x| names.any(|name| name == x))
            }
            (Variables::One(x), Variables::Several(names, _)) => names.contains(x),
            _ => self == others,
        }
    }

    /// All these variables and others, those of the second list last.
    pub fn and(&self, others: &Variables) -> Variables {
        let (mut names, mut order) = (Vec::new(), None);
        for variables in [self, others] {
            match variables {
                Variables::None => {}
                Variables::One(x) => names.push(x.clone()),
                Variables::Several(more, own) => {
                    names.extend(more.iter().cloned());
                    order = order.or(Some(*own));
                }
            }
        }
        Variables::Several(names, order.unwrap_or(Order::Lex))
    }
}

/// The name that SymPy has for an order.
pub fn order_name(order: Order) -> &'static str {
    match order {
        Order::Lex => "lex",
        Order::Grlex => "grlex",
        Order::Grevlex => "grevlex",
    }
}

/// A number without its ring.
#[derive(Clone)]
pub enum Plain {
    Integer(Integer),
    Fraction(Fraction),
    /// The first number modulo the second one.
    Residue(Integer, Integer),
}

/// What the way between rings needs to know about a ring of numbers.
pub trait Numbers: Listed {
    fn kind(&self) -> Kind;
    /// The ring as Python code.
    fn name(&self) -> String;
    /// A number of this ring as Python code.
    fn show(&self, a: &Self::Element) -> String;
    /// The number without this ring.
    fn give(&self, a: &Self::Element) -> Result<Plain>;
    /// About how many words of memory the number takes.
    fn length(&self, _: &Self::Element) -> usize {
        1
    }
    /// The same number in a simpler ring: an integer for a number modulo n.
    fn lifted(&self, a: &Self::Element) -> Result<Value> {
        match self.give(a)? {
            Plain::Residue(value, _) => Ok(Listed::keep(Element { ring: Arc::new(ZZ), value })),
            _ => Err(Error::invalid(format!("{} has nothing to lift", self.name()))),
        }
    }

    /// The number in this ring.
    fn accept(&self, number: &Plain) -> Result<Self::Element> {
        match number {
            Plain::Integer(n) => Ok(self.integer(n)),
            Plain::Fraction(x) => {
                let [above, below] = [x.numerator(), x.denominator()].map(|n| self.integer(n));
                let no_way =
                    |_| Error::NotInvertible(format!("{x} has no place in {}", self.name()));
                self.divide(&above, &below).map_err(no_way)
            }
            Plain::Residue(n, modulus) if self.is_zero(&self.integer(modulus)) => {
                Ok(self.integer(n))
            }
            Plain::Residue(_, modulus) => {
                let why = format!("numbers modulo {modulus} have no place in {}", self.name());
                Err(Error::invalid(why))
            }
        }
    }

    /// The element with these coefficients, for a field whose elements are polynomials.
    fn take_poly(&self, _: &Value) -> Option<Result<Self::Element>> {
        None
    }
    /// The variable as an element, for a field whose elements are polynomials.
    fn variable_itself(&self) -> Option<Self::Element> {
        None
    }
}

impl Numbers for Integers {
    fn kind(&self) -> Kind {
        Kind::Integers
    }
    fn name(&self) -> String {
        "ZZ".into()
    }
    fn show(&self, a: &Integer) -> String {
        a.to_string()
    }
    fn give(&self, a: &Integer) -> Result<Plain> {
        Ok(Plain::Integer(a.clone()))
    }
    fn length(&self, a: &Integer) -> usize {
        a.bits() / 64 + 1
    }
    fn accept(&self, number: &Plain) -> Result<Integer> {
        match number {
            Plain::Integer(n) | Plain::Residue(n, _) => Ok(n.clone()),
            Plain::Fraction(x) => {
                let no_way = || Error::invalid(format!("{x} is not an integer"));
                x.to_integer().cloned().ok_or_else(no_way)
            }
        }
    }
}

impl Numbers for Rationals {
    fn kind(&self) -> Kind {
        Kind::Rationals
    }
    fn name(&self) -> String {
        "QQ".into()
    }
    fn show(&self, a: &Fraction) -> String {
        match a.to_integer() {
            Some(n) => n.to_string(),
            // 1/2 would be a rounded number for Python.
            None => format!("QQ({}, {})", a.numerator(), a.denominator()),
        }
    }
    fn give(&self, a: &Fraction) -> Result<Plain> {
        Ok(Plain::Fraction(a.clone()))
    }
    fn length(&self, a: &Fraction) -> usize {
        (a.numerator().bits() + a.denominator().bits()) / 64 + 1
    }
}

macro_rules! residues {
    ($($ring:ty: $kind:ident, $name:literal, $length:expr;)*) => {$(
        impl Numbers for $ring {
            fn kind(&self) -> Kind {
                Kind::$kind(self.characteristic())
            }
            fn name(&self) -> String {
                format!($name, self.characteristic())
            }
            fn show(&self, a: &Self::Element) -> String {
                format!("{}({})", self.name(), self.text(a))
            }
            fn give(&self, a: &Self::Element) -> Result<Plain> {
                Ok(Plain::Residue(Integer::from(a.clone()), self.characteristic()))
            }
            fn length(&self, a: &Self::Element) -> usize {
                $length(a)
            }
        }
    )*};
}
residues! {
    ResiduesModN: Residues, "Zmod({})", |_| 1;
    LongResiduesModN: Residues, "Zmod({})", |a: &Integer| a.bits() / 64 + 1;
    PrimeField: Prime, "GF({})", |_| 1;
    OnGpu: OnGpu, "GF({}).on(Gpu())", |_| 1;
    // Nobody has proved that such a number is a prime.
    LongPrimeField: Prime, "GF({}, check=False)", |a: &Integer| a.bits() / 64 + 1;
}

/// The name of a field with p^k elements as Python code.
fn extension_name(prime: &str, polys: &str, modulus: Option<String>, degree: usize) -> String {
    let (p, trust) = prime.trim_end_matches(')').split_once(", ").unwrap_or((prime, ""));
    let p = p.trim_end_matches(')');
    let mut name = format!("{p}, {degree}");
    if polys != "a" {
        name += &format!(", name={polys:?}");
    }
    if let Some(modulus) = modulus {
        name += &format!(", modulus={modulus}");
    }
    if !trust.is_empty() {
        name += &format!(", {trust}");
    }
    name + ")"
}

/// Coefficients from the lowest one on as Python code.
fn list_text<R: Ring>(ring: &R, f: &[R::Element]) -> String {
    let texts: Vec<String> = f.iter().map(|c| ring.text(c)).collect();
    format!("[{}]", texts.join(", "))
}

/// An element of a field of polynomials as Python code.
fn show_poly<F: Numbers>(name: &str, base: &F, f: &[F::Element]) -> String {
    match f {
        [] => format!("{name}(0)"),
        [c] => format!("{name}({})", base.text(c)),
        _ => format!("{name}({})", list_text(base, f)),
    }
}

/// The number that a constant polynomial is.
fn give_constant<R: Numbers>(polys: &PolyRing<R>, f: &Poly<R>) -> Result<Plain> {
    match &f[..] {
        [] => Ok(Plain::Integer(Integer::ZERO)),
        [c] => polys.base().give(c),
        _ => Err(Error::invalid(format!("{} is not a constant", polys.text(f)))),
    }
}

/// The coefficients of a polynomial over GF(p), or nothing if this is something else.
fn coefficients_over<'a, F: Listed>(base: &F, value: &'a Value) -> Option<&'a Poly<F>>
where
    PolyRing<F>: Listed<Element = Poly<F>>,
{
    let f = <PolyRing<F> as Listed>::find(value)?;
    (f.ring.base() == base).then_some(&f.value)
}

impl Numbers for SmallField {
    fn kind(&self) -> Kind {
        Kind::Extension(self.characteristic())
    }
    fn name(&self) -> String {
        let (ring, modulus) = (self.ring(), list_text(self.ring().base(), self.modulus()));
        let modulus = (!self.has_standard_modulus()).then_some(modulus);
        extension_name(&ring.base().name(), ring.variable(), modulus, self.degree())
    }
    fn show(&self, a: &u16) -> String {
        show_poly(&self.name(), self.ring().base(), &self.polynomial(*a))
    }
    fn give(&self, a: &u16) -> Result<Plain> {
        give_constant(self.ring(), &self.polynomial(*a))
    }
    fn lifted(&self, a: &u16) -> Result<Value> {
        let ring = Arc::new(self.ring().clone());
        Ok(Listed::keep(Element { ring, value: self.polynomial(*a) }))
    }
    fn take_poly(&self, value: &Value) -> Option<Result<u16>> {
        coefficients_over(self.ring().base(), value).map(|f| self.element(f))
    }
    fn variable_itself(&self) -> Option<u16> {
        Some(self.generator())
    }
}

impl<F: Field + Coefficients + Numbers> Numbers for ExtensionField<F>
where
    ExtensionField<F>: Listed<Element = Poly<F>>,
    PolyRing<F>: Listed<Element = Poly<F>>,
{
    fn kind(&self) -> Kind {
        Kind::Extension(self.characteristic())
    }
    fn name(&self) -> String {
        let (ring, modulus) = (self.ring(), list_text(self.ring().base(), self.modulus()));
        let modulus = (!self.has_standard_modulus()).then_some(modulus);
        extension_name(&ring.base().name(), ring.variable(), modulus, self.degree())
    }
    fn show(&self, a: &Poly<F>) -> String {
        show_poly(&self.name(), self.ring().base(), a)
    }
    fn give(&self, a: &Poly<F>) -> Result<Plain> {
        give_constant(self.ring(), a)
    }
    fn length(&self, a: &Poly<F>) -> usize {
        a.iter().map(|c| self.ring().base().length(c)).sum()
    }
    fn lifted(&self, a: &Poly<F>) -> Result<Value> {
        Ok(Listed::keep(Element { ring: Arc::new(self.ring().clone()), value: a.clone() }))
    }
    fn take_poly(&self, value: &Value) -> Option<Result<Poly<F>>> {
        coefficients_over(self.ring().base(), value).map(|f| Ok(self.element(f)))
    }
    fn variable_itself(&self) -> Option<Poly<F>> {
        Some(self.generator())
    }
}

/// The same questions for every ring on the list.
pub trait Convert: Listed {
    /// The ring of numbers, and the variables.
    fn parts(&self) -> (AnyRing, Kind, Variables);
    /// The ring as Python code.
    fn code(&self) -> String;
    /// An element as Python code that gives the same element.
    fn show_element(&self, a: &Self::Element) -> String;
    /// The number that an element is.
    fn number(&self, a: &Self::Element) -> Result<Plain>;
    /// Coefficients from the lowest one on.
    fn numbers(&self, a: &Self::Element) -> Result<Vec<Plain>>;
    /// About how many words of memory the element takes.
    fn words(&self, a: &Self::Element) -> usize;
    /// The same element in a simpler ring: an integer for a number modulo n, and a polynomial for an
    /// element of a larger finite field.
    fn lift(&self, a: &Self::Element) -> Result<Value>;
    /// The element of this ring that another value stands for.
    fn take(&self, value: &Value) -> Result<Self::Element>;
    /// The variables as elements.
    fn generators(&self) -> Vec<Self::Element>;
}

macro_rules! convert_numbers {
    ($($ring:ty),*) => {$(
        impl Convert for $ring {
            fn parts(&self) -> (AnyRing, Kind, Variables) {
                (Self::any(Arc::new(self.clone())), self.kind(), Variables::None)
            }
            fn code(&self) -> String {
                self.name()
            }
            fn show_element(&self, a: &Self::Element) -> String {
                self.show(a)
            }
            fn number(&self, a: &Self::Element) -> Result<Plain> {
                self.give(a)
            }
            fn numbers(&self, a: &Self::Element) -> Result<Vec<Plain>> {
                Ok(vec![self.give(a)?])
            }
            fn words(&self, a: &Self::Element) -> usize {
                self.length(a)
            }
            fn lift(&self, a: &Self::Element) -> Result<Value> {
                self.lifted(a)
            }
            fn take(&self, value: &Value) -> Result<Self::Element> {
                if let Some(own) = Self::find(value).filter(|own| *own.ring == *self) {
                    return Ok(own.value.clone());
                }
                if let Some(element) = self.take_poly(value) {
                    return element;
                }
                self.accept(&each!(Value, value, x => x.ring.number(&x.value))?)
            }
            fn generators(&self) -> Vec<Self::Element> {
                self.variable_itself().into_iter().collect()
            }
        }
    )*};
}
convert_numbers!(
    Integers,
    Rationals,
    ResiduesModN,
    LongResiduesModN,
    PrimeField,
    OnGpu,
    LongPrimeField,
    SmallField,
    ExtensionField<PrimeField>,
    ExtensionField<LongPrimeField>
);

impl<R: Numbers + Convert> Convert for PolyRing<R>
where
    PolyRing<R>: Listed<Element = Poly<R>>,
{
    fn parts(&self) -> (AnyRing, Kind, Variables) {
        let variables = Variables::One(self.variable().to_owned());
        (R::any(Arc::new(self.base().clone())), self.base().kind(), variables)
    }
    fn code(&self) -> String {
        self.parts().2.code(&self.base().name())
    }
    fn show_element(&self, a: &Poly<R>) -> String {
        with_exact_constant(self.text(a))
    }
    fn number(&self, a: &Poly<R>) -> Result<Plain> {
        give_constant(self, a)
    }
    fn numbers(&self, a: &Poly<R>) -> Result<Vec<Plain>> {
        a.iter().map(|c| self.base().give(c)).collect()
    }
    fn words(&self, a: &Poly<R>) -> usize {
        a.iter().map(|c| self.base().length(c)).sum()
    }
    fn lift(&self, _: &Poly<R>) -> Result<Value> {
        let way = format!("ZZ[{:?}](f)", self.variable());
        Err(Error::unsupported(format!("lifting a polynomial. Write {way} instead")))
    }
    fn take(&self, value: &Value) -> Result<Poly<R>> {
        if let Some(own) = Self::find(value).filter(|own| *own.ring == *self) {
            return Ok(own.value.clone());
        }
        let base = self.base();
        each_poly!(Value, value, f => {
            if f.value.len() > 1 && f.ring.variable() != self.variable() {
                return Err(no_place(f.ring.text(&f.value), self.code()));
            }
            let numbers = f.ring.numbers(&f.value)?;
            let coefficients = numbers.iter().map(|c| base.accept(c));
            Ok(self.trim(coefficients.collect::<Result<_>>()?))
        }, each_several!(Value, value, f => {
            let place = f.ring.variables().iter().position(|x| x == self.variable());
            let mut terms = Vec::new();
            for (exponents, c) in f.ring.terms(&f.value) {
                let e = place.map_or(0, |place| exponents[place]);
                if exponents.iter().sum::<u64>() != e {
                    return Err(no_place(f.ring.text(&f.value), self.code()));
                }
                terms.push((e, base.accept(&f.ring.base().give(c)?)?));
            }
            from_sparse(self, terms)
        }, Ok(self.constant(base.take(value)?))))
    }
    fn generators(&self) -> Vec<Poly<R>> {
        vec![self.generator()]
    }
}

/// The error for a polynomial with a variable that a ring doesn't have.
fn no_place(f: String, ring: String) -> Error {
    Error::invalid(format!("{f} has no place in {ring}"))
}

/// The polynomial with these exponents and coefficients.
pub fn from_sparse<R: Ring>(ring: &PolyRing<R>, terms: Vec<(u64, R::Element)>) -> Result<Poly<R>> {
    let base = ring.base();
    let length = terms.iter().map(|(e, _)| e.saturating_add(1)).max().unwrap_or(0);
    let length = usize::try_from(length).unwrap_or(usize::MAX);
    let _room = Limits::none().room(length.saturating_mul(size_of::<R::Element>()))?;
    let mut list = vec![base.zero(); length];
    terms.into_iter().for_each(|(e, c)| list[e as usize] = base.add(&list[e as usize], &c));
    Ok(ring.trim(list))
}

/// The exponents of each term of a polynomial, and its coefficient. A number has no exponents.
pub fn terms(value: &Value) -> Result<Vec<(Vec<u64>, Plain)>> {
    each_several!(Value, value, f => {
        f.ring.terms(&f.value).map(|(e, c)| Ok((e, f.ring.base().give(c)?))).collect()
    }, each_poly!(Value, value, f => {
        let numbers = f.ring.numbers(&f.value)?.into_iter().enumerate().rev();
        Ok(numbers.map(|(e, c)| (vec![e as u64], c)).collect())
    }, Ok(vec![(vec![], each!(Value, value, x => x.ring.number(&x.value))?)])))
}

/// A polynomial in another ring, where its variable i gets the place `places[i]`. `None` is for a variable
/// that doesn't occur in it.
pub fn place_variables(f: &Value, places: &[Option<usize>], ring: &AnyRing) -> Result<Value> {
    let (count, name) = each!(AnyRing, ring, ring => (ring.generators().len(), ring.code()));
    let no_place =
        || Error::invalid(format!("a variable of the polynomial has no place in {name}"));
    let mut placed = Vec::new();
    for (exponents, number) in terms(f)? {
        let mut own = vec![0; count];
        for (i, e) in exponents.into_iter().enumerate().filter(|(_, e)| *e > 0) {
            let place = places.get(i).copied().flatten().filter(|place| *place < count);
            own[place.ok_or_else(no_place)?] += e;
        }
        placed.push((own, number));
    }
    each_several!(AnyRing, ring, ring => {
        let terms = placed.iter().map(|(e, c)| Ok((e.clone(), ring.base().accept(c)?)));
        let value = ring.from_terms(terms.collect::<Result<Vec<_>>>()?)?;
        Ok(Listed::keep(Element { ring: Arc::clone(ring), value }))
    }, each_poly!(AnyRing, ring, ring => {
        let terms = placed.iter().map(|(e, c)| Ok((e[0], ring.base().accept(c)?)));
        let value = from_sparse(ring, terms.collect::<Result<_>>()?)?;
        Ok(Listed::keep(Element { ring: Arc::clone(ring), value }))
    }, {
        let number = placed.into_iter().next().map_or(Plain::Integer(Integer::ZERO), |(_, c)| c);
        convert(&as_value(number)?, ring)
    }))
}

/// A number as a value of its own ring.
fn as_value(number: Plain) -> Result<Value> {
    Ok(match number {
        Plain::Integer(value) => Listed::keep(Element { ring: Arc::new(ZZ), value }),
        Plain::Fraction(value) => Listed::keep(Element { ring: Arc::new(QQ), value }),
        Plain::Residue(value, n) => {
            let ring = LongResiduesModN::new(n)?;
            Listed::keep(Element { value: ring.integer(&value), ring: Arc::new(ring) })
        }
    })
}

/// The text of a polynomial as Python code. A fraction as the constant term is the last word, and 1/2 is a
/// rounded number for Python.
fn with_exact_constant(text: String) -> String {
    let place = text.rfind(' ').map_or(0, |place| place + 1);
    let (start, last) = text.split_at(place);
    let (sign, size) = last.split_at(usize::from(last.starts_with('-')));
    match size.split_once('/') {
        Some((above, below)) if above.bytes().all(|x| x.is_ascii_digit()) => {
            format!("{start}{sign}QQ({above}, {below})")
        }
        _ => text,
    }
}

impl<R: Numbers + Convert + Multivariate> Convert for MPolyRing<R>
where
    MPolyRing<R>: Listed<Element = MPoly<R::Element>>,
{
    fn parts(&self) -> (AnyRing, Kind, Variables) {
        let variables = Variables::Several(self.variables().to_vec(), self.order());
        (R::any(Arc::new(self.base().clone())), self.base().kind(), variables)
    }
    fn code(&self) -> String {
        self.parts().2.code(&self.base().name())
    }
    fn show_element(&self, a: &MPoly<R::Element>) -> String {
        with_exact_constant(self.text(a))
    }
    fn number(&self, a: &MPoly<R::Element>) -> Result<Plain> {
        match (self.total_degree(a), a.coefficients()) {
            (Some(0), [c]) => self.base().give(c),
            (None, _) => Ok(Plain::Integer(Integer::ZERO)),
            _ => Err(Error::invalid(format!("{} is not a constant", self.text(a)))),
        }
    }
    fn numbers(&self, a: &MPoly<R::Element>) -> Result<Vec<Plain>> {
        let why = format!("{} has several variables, and no list of coefficients", self.text(a));
        Err(Error::invalid(why))
    }
    fn words(&self, a: &MPoly<R::Element>) -> usize {
        a.coefficients().iter().map(|c| 1 + self.base().length(c)).sum()
    }
    fn lift(&self, _: &MPoly<R::Element>) -> Result<Value> {
        let way = self.parts().2.code("ZZ");
        Err(Error::unsupported(format!("lifting a polynomial. Write {way}(f) instead")))
    }
    fn take(&self, value: &Value) -> Result<MPoly<R::Element>> {
        if let Some(own) = Self::find(value).filter(|own| *own.ring == *self) {
            return Ok(own.value.clone());
        }
        let base = self.base();
        each_several!(Value, value, f => {
            let number = |c: &_| base.accept(&f.ring.base().give(c)?);
            self.convert(&f.ring, &f.value, number)
        }, each_poly!(Value, value, f => {
            let place = self.variables().iter().position(|x| x == f.ring.variable());
            if place.is_none() && f.value.len() > 1 {
                return Err(no_place(f.ring.text(&f.value), self.code()));
            }
            let term = |(e, c): (usize, &Plain)| {
                let mut exponents = vec![0; self.variables().len()];
                place.into_iter().for_each(|place| exponents[place] = e as u64);
                Ok((exponents, base.accept(c)?))
            };
            let numbers = f.ring.numbers(&f.value)?;
            self.from_terms(numbers.iter().enumerate().map(term).collect::<Result<Vec<_>>>()?)
        }, Ok(self.constant(base.take(value)?))))
    }
    fn generators(&self) -> Vec<MPoly<R::Element>> {
        (0..self.variables().len()).filter_map(|i| self.generator(i).ok()).collect()
    }
}

/// Whether two rings are the same.
pub fn is_same(a: &AnyRing, b: &AnyRing) -> bool {
    each!(AnyRing, a, a => same_ring(a, b))
}

fn same_ring<R: Listed>(a: &Arc<R>, b: &AnyRing) -> bool {
    // The zero of a ring stands for the ring, so that one search for the type is enough.
    let zero =
        each!(AnyRing, b, b => Listed::keep(Element { ring: Arc::clone(b), value: b.zero() }));
    R::find(&zero).is_some_and(|b| Arc::ptr_eq(a, &b.ring) || **a == *b.ring)
}

/// The smallest ring that both of these get to by themselves.
pub fn common(a: &AnyRing, b: &AnyRing) -> Result<AnyRing> {
    let no_ring = |way: String| {
        let [a, b] = [a, b].map(|ring| each!(AnyRing, ring, ring => ring.code()));
        Error::invalid(format!("{a} and {b} have no common ring. {way}"))
    };
    let (base, kind, x) = each!(AnyRing, a, a => a.parts());
    let (other, other_kind, y) = each!(AnyRing, b, b => b.parts());
    let numbers = if is_same(&base, &other) || goes_by_itself(&other_kind, &kind) {
        base
    } else if goes_by_itself(&kind, &other_kind) {
        other
    } else {
        return Err(no_ring("Move one of the values with R(x)".into()));
    };
    let variables = if x.are_in(&y) { &y } else { &x };
    if !y.are_in(variables) {
        return Err(no_ring("Move both values with R(x) to one that has all variables".into()));
    }
    each!(AnyRing, &numbers, ring => ring.polynomials(variables))
}

/// The ring with the quotients: fractions in place of integers.
pub fn with_quotients(ring: &AnyRing) -> Result<AnyRing> {
    let (_, kind, variables) = each!(AnyRing, ring, ring => ring.parts());
    if kind == Kind::Integers { QQ.polynomials(&variables) } else { Ok(ring.clone()) }
}

/// The polynomials in one more variable, which comes first.
pub fn with_variable(ring: &AnyRing, name: &str) -> Result<AnyRing> {
    let (base, _, others) = each!(AnyRing, ring, ring => ring.parts());
    let one = Variables::One(name.to_owned());
    let variables = if others == Variables::None { one } else { one.and(&others) };
    each!(AnyRing, &base, base => base.polynomials(&variables))
}

/// A number as an expression. The elements of other rings are none by themselves.
pub fn to_expression(value: &Value) -> Option<Expr> {
    match value {
        Value::Integers(n) => Some(Expr::integer(n.value.clone())),
        Value::Rationals(x) => Some(Expr::number(x.value.clone())),
        _ => None,
    }
}

/// A value in another ring, on request.
pub fn convert(value: &Value, ring: &AnyRing) -> Result<Value> {
    each!(AnyRing, ring, ring => {
        Ok(Listed::keep(Element { ring: Arc::clone(ring), value: ring.take(value)? }))
    })
}

/// A matrix over another ring, on request.
pub fn convert_matrix(matrix: &AnyMatrix, ring: &AnyRing) -> Result<AnyMatrix> {
    each!(AnyRing, ring, ring => {
        let matrix = each!(AnyMatrix, matrix, a => a.matrix.try_map(|x| ring.take(&a.entry(x.clone()))))?;
        Ok(Listed::keep_matrix(MatrixOver { ring: Arc::clone(ring), matrix }))
    })
}
