//! How a number gets from one ring to another. No other file decides that.
//!
//! | From | To | |
//! |---|---|---|
//! | integers | every ring | by itself |
//! | GF(p) | GF(p^k) | by itself |
//! | any ring R | R\[x\] | by itself |
//! | R\[x\] | S\[x\] | as R gets to S |
//! | integers, fractions | expressions | by itself |
//! | fractions | rings in which the denominator has an inverse | on request |
//! | integers mod n | rings in which n is 0, and the integers | on request |
//! | R\[x\], if the polynomial is a constant | R | on request |
//! | polynomials over GF(p) | GF(p^k) | on request |
//!
//! "By itself" means that a sum of both is in the second ring. "On request" means that somebody has to
//! write the ring and the number in brackets.

use crate::rings::{AnyMatrix, AnyRing, Element, Listed, MatrixOver, Value, each, each_poly};
use sorrel_base::{Error, Result};
use sorrel_expr::Expr;
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_int::{Fraction, Integer};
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
    /// A larger field of this characteristic.
    Extension(Integer),
}

/// Whether the numbers of one ring get into another ring by themselves.
fn goes_by_itself(from: &Kind, to: &Kind) -> bool {
    match (from, to) {
        (Kind::Integers, _) => true,
        (Kind::Prime(p), Kind::Extension(q)) => p == q,
        _ => false,
    }
}

/// A number without its ring.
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
    /// The ring of numbers, and the variable if there is one.
    fn parts(&self) -> (AnyRing, Kind, Option<&str>);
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
    /// The variable as an element, if there is one.
    fn variable_element(&self) -> Option<Self::Element>;
}

macro_rules! convert_numbers {
    ($($ring:ty),*) => {$(
        impl Convert for $ring {
            fn parts(&self) -> (AnyRing, Kind, Option<&str>) {
                (Self::any(Arc::new(self.clone())), self.kind(), None)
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
            fn variable_element(&self) -> Option<Self::Element> {
                self.variable_itself()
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
    LongPrimeField,
    SmallField,
    ExtensionField<PrimeField>,
    ExtensionField<LongPrimeField>
);

impl<R: Numbers + Convert> Convert for PolyRing<R>
where
    PolyRing<R>: Listed<Element = Poly<R>>,
{
    fn parts(&self) -> (AnyRing, Kind, Option<&str>) {
        (R::any(Arc::new(self.base().clone())), self.base().kind(), Some(self.variable()))
    }
    fn code(&self) -> String {
        format!("{}[{:?}]", self.base().name(), self.variable())
    }
    fn show_element(&self, a: &Poly<R>) -> String {
        let text = self.text(a);
        // A fraction as the constant term is the last word, and 1/2 is a rounded number for Python.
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
                let why = format!("{} has no place in {}", f.ring.text(&f.value), self.code());
                return Err(Error::invalid(why));
            }
            let numbers = f.ring.numbers(&f.value)?;
            let coefficients = numbers.iter().map(|c| base.accept(c));
            Ok(self.trim(coefficients.collect::<Result<_>>()?))
        }, Ok(self.constant(base.take(value)?)))
    }
    fn variable_element(&self) -> Option<Poly<R>> {
        Some(self.generator())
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
    let no_ring = || {
        let [a, b] = [a, b].map(|ring| each!(AnyRing, ring, ring => ring.code()));
        Error::invalid(format!("{a} and {b} have no common ring. Move one of the values with R(x)"))
    };
    let (base, kind, x) = each!(AnyRing, a, a => a.parts());
    let (other, other_kind, y) = each!(AnyRing, b, b => b.parts());
    let numbers = if is_same(&base, &other) || goes_by_itself(&other_kind, &kind) {
        base
    } else if goes_by_itself(&kind, &other_kind) {
        other
    } else {
        return Err(no_ring());
    };
    match (x, y) {
        (None, None) => Ok(numbers),
        (Some(x), Some(y)) if x != y => {
            Err(Error::unsupported(format!("polynomials in both {x} and {y}")))
        }
        (Some(x), _) | (_, Some(x)) => each!(AnyRing, &numbers, ring => ring.polynomials(x)),
    }
}

/// The ring with the quotients: fractions in place of integers.
pub fn with_quotients(ring: &AnyRing) -> Result<AnyRing> {
    let (_, kind, variable) = each!(AnyRing, ring, ring => ring.parts());
    match variable {
        _ if kind != Kind::Integers => Ok(ring.clone()),
        Some(variable) => QQ.polynomials(variable),
        None => Ok(Rationals::any(Arc::new(QQ))),
    }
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
