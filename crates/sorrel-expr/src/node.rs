//! What an expression is made of.
//!
//! A sum is a number and a list from term to factor, and a product is a number and a list of powers. That is
//! how SymEngine stores them (Copyright 2013-2017 SymEngine Development Team, MIT licence).

use crate::facts::Facts;
use sorrel_base::{Error, Result};
use sorrel_int::{Fraction, Integer};
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, OnceLock};

/// Deeper expressions are refused. Each walk through one takes a piece of the stack for every level, and
/// some systems give a program only one megabyte of it.
const DEEPEST: u32 = 250;

/// A symbolic expression such as `2*x**2 + y`.
///
/// It is always in its simple form: `x + x` is the same expression as `2*x`. It never changes, and copies
/// share their memory.
///
/// ```
/// use sorrel_expr::Expr;
/// let x = Expr::symbol("x");
/// assert_eq!(x.plus(&x)?, x.times(&Expr::integer(2))?);
/// # Ok::<(), sorrel_base::Error>(())
/// ```
#[derive(Clone)]
pub struct Expr(Arc<Node>);

struct Node {
    hash: u64,
    depth: u32,
    /// How many nodes there are with all parts, as soon as somebody has asked. A part that is there twice
    /// counts twice.
    size: OnceLock<u32>,
    kind: Kind,
}

/// The kinds of expressions, with their parts.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    /// An integer or a fraction.
    Number(Fraction),
    /// One of the numbers that have a name.
    Constant(Constant),
    /// A letter or a word that stands for something.
    Symbol(Symbol),
    /// A sum with at least two parts.
    Sum(Sum),
    /// A product with at least two parts.
    Product(Product),
    /// A base and an exponent.
    Power(Expr, Expr),
    /// A function that is known by its name only, and its arguments.
    Function(Arc<str>, Vec<Expr>),
}

/// The numbers that have a name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Constant {
    /// Euler's number, 2.718...
    E,
    /// The square root of -1.
    I,
    /// 3.14159...
    Pi,
}

/// A letter or a word that stands for something, and what is known about it.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Symbol {
    pub(crate) name: Arc<str>,
    pub(crate) facts: Facts,
}

/// A number plus terms, each with a factor that isn't zero. The terms are different, and in the order of
/// [`Expr`]. No term is a number, and no term has a number in front.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Sum {
    pub(crate) number: Fraction,
    pub(crate) terms: Vec<(Expr, Fraction)>,
}

/// A number that isn't zero times factors, in the order of their bases. No factor is a number or a product.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Product {
    pub(crate) number: Fraction,
    pub(crate) factors: Vec<Expr>,
}

impl Symbol {
    /// The name.
    ///
    /// ```
    /// use sorrel_expr::{Expr, Kind};
    /// let x = Expr::symbol("x");
    /// assert!(matches!(x.kind(), Kind::Symbol(symbol) if symbol.name() == "x"));
    /// ```
    pub fn name(&self) -> &str {
        &self.name
    }

    /// What is known about it.
    ///
    /// ```
    /// use sorrel_expr::{Expr, Facts, Kind};
    /// let n = Expr::symbol_with("n", Facts::new(&[("integer", true)])?);
    /// assert!(matches!(n.kind(), Kind::Symbol(symbol) if symbol.facts().is("integer") == Some(true)));
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn facts(&self) -> &Facts {
        &self.facts
    }
}

impl Expr {
    /// An expression from its parts, which have to be in their simple form already.
    pub(crate) fn from_kind(kind: Kind) -> Result<Expr> {
        let depth = 1 + kind.deepest_part();
        if depth > DEEPEST {
            let what = format!("expressions that are nested more than {DEEPEST} levels deep");
            return Err(Error::unsupported(what));
        }
        Ok(Expr(Arc::new(Node { hash: kind.hash(), depth, size: OnceLock::new(), kind })))
    }

    /// The same for something without parts, which is never too deep.
    fn atom(kind: Kind) -> Expr {
        Expr(Arc::new(Node { hash: kind.hash(), depth: 1, size: OnceLock::new(), kind }))
    }

    /// An integer or a fraction.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// use sorrel_int::Fraction;
    /// assert_eq!(Expr::number(Fraction::new(2, 4)?).to_string(), "1/2");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn number(number: Fraction) -> Expr {
        Expr::atom(Kind::Number(number))
    }

    /// An integer.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// assert_eq!(Expr::integer(-7).to_string(), "-7");
    /// ```
    pub fn integer(n: impl Into<Integer>) -> Expr {
        Expr::number(Fraction::from(n.into()))
    }

    /// One of the numbers with a name.
    ///
    /// ```
    /// use sorrel_expr::{Constant, Expr};
    /// assert_eq!(Expr::constant(Constant::Pi).to_string(), "pi");
    /// ```
    pub fn constant(constant: Constant) -> Expr {
        Expr::atom(Kind::Constant(constant))
    }

    /// A symbol about which nothing is known.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// assert_eq!(Expr::symbol("x").to_string(), "x");
    /// ```
    pub fn symbol(name: &str) -> Expr {
        Expr::symbol_with(name, Facts::default())
    }

    /// A symbol about which something is known. It is another symbol than the one without these facts.
    ///
    /// ```
    /// use sorrel_expr::{Expr, Facts};
    /// let positive = Facts::new(&[("positive", true)])?;
    /// assert_ne!(Expr::symbol_with("x", positive), Expr::symbol("x"));
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn symbol_with(name: &str, facts: Facts) -> Expr {
        Expr::atom(Kind::Symbol(Symbol { name: name.into(), facts }))
    }

    /// A function that is known by its name only, at some arguments.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// let x = Expr::symbol("x");
    /// assert_eq!(Expr::function("f", vec![x])?.to_string(), "f(x)");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn function(name: &str, arguments: Vec<Expr>) -> Result<Expr> {
        Expr::from_kind(Kind::Function(name.into(), arguments))
    }

    /// Which kind of expression this is, with its parts.
    ///
    /// ```
    /// use sorrel_expr::{Expr, Kind};
    /// assert!(matches!(Expr::integer(3).kind(), Kind::Number(three) if *three == 3.into()));
    /// ```
    pub fn kind(&self) -> &Kind {
        &self.0.kind
    }

    /// The number, if this is one.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// assert_eq!(Expr::integer(3).as_number(), Some(&3.into()));
    /// assert_eq!(Expr::symbol("x").as_number(), None);
    /// ```
    pub fn as_number(&self) -> Option<&Fraction> {
        match self.kind() {
            Kind::Number(number) => Some(number),
            _ => None,
        }
    }

    /// Whether this is the number n.
    pub(crate) fn is_integer_value(&self, n: i64) -> bool {
        self.as_number().and_then(Fraction::to_integer).is_some_and(|number| *number == n)
    }

    /// How many symbols, numbers and operations the expression is made of, up to 2^32.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// assert_eq!(Expr::read("x**2 + y", &Limits::none())?.size(), 5);
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn size(&self) -> u32 {
        *self.0.size.get_or_init(|| self.kind().size())
    }

    /// The direct parts: the terms of a sum, the factors of a product, the base and the exponent of a power,
    /// or the arguments of a function. A number comes first.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let parts = Expr::read("2*x**3", &Limits::none())?.parts()?;
    /// assert_eq!(parts.iter().map(Expr::to_string).collect::<Vec<_>>(), ["2", "x**3"]);
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn parts(&self) -> Result<Vec<Expr>> {
        match self.kind() {
            Kind::Number(_) | Kind::Constant(_) | Kind::Symbol(_) => Ok(Vec::new()),
            Kind::Sum(_) => {
                let mut terms = self.ordered_terms()?;
                let is_number = |term: &Expr| term.as_number().is_some();
                if let Some(place) = terms.iter().position(is_number) {
                    terms[..=place].rotate_right(1);
                }
                Ok(terms)
            }
            Kind::Product(_) => self.ordered_factors(),
            Kind::Power(base, exponent) => Ok(vec![base.clone(), exponent.clone()]),
            Kind::Function(_, arguments) => Ok(arguments.clone()),
        }
    }

    /// Base and exponent. Anything but a power has the exponent 1, which is `None` here.
    pub(crate) fn split_power(&self) -> (&Expr, Option<&Expr>) {
        match self.kind() {
            Kind::Power(base, exponent) => (base, Some(exponent)),
            _ => (self, None),
        }
    }

    /// The number in front and the other factors. A number has no other factors.
    pub(crate) fn split_number(&self) -> (Fraction, &[Expr]) {
        match self.kind() {
            Kind::Number(number) => (number.clone(), &[]),
            Kind::Product(product) => (product.number.clone(), &product.factors),
            _ => (Fraction::ONE, std::slice::from_ref(self)),
        }
    }

    /// The number in front, and an expression with the other factors.
    pub(crate) fn number_and_rest(&self) -> Result<(Fraction, Expr)> {
        match self.kind() {
            Kind::Number(number) => Ok((number.clone(), Expr::integer(1))),
            Kind::Product(product) if product.number != Fraction::ONE => {
                Ok((product.number.clone(), Expr::from_factors(product.factors.clone())?))
            }
            _ => Ok((Fraction::ONE, self.clone())),
        }
    }

    /// Changes a sum in place. That works only if nobody else has it, and `None` says that somebody has.
    pub(crate) fn sum_in_place(
        &mut self,
        new: &Expr,
        change: impl FnOnce(&mut Sum),
    ) -> Option<Result<()>> {
        let node = Arc::get_mut(&mut self.0)?;
        let Kind::Sum(sum) = &mut node.kind else { return None };
        change(sum);
        node.depth = node.depth.max(new.0.depth + 1);
        node.hash = node.kind.hash();
        node.size.take();
        let what = "expressions that are nested too deep";
        Some(if node.depth > DEEPEST { Err(Error::unsupported(what)) } else { Ok(()) })
    }
}

impl Kind {
    fn deepest_part(&self) -> u32 {
        let deepest = |parts: &[Expr]| parts.iter().map(|part| part.0.depth).max().unwrap_or(0);
        match self {
            Kind::Number(_) | Kind::Constant(_) | Kind::Symbol(_) => 0,
            Kind::Sum(sum) => sum.terms.iter().map(|(term, _)| term.0.depth).max().unwrap_or(0),
            Kind::Product(product) => deepest(&product.factors),
            Kind::Power(base, exponent) => base.0.depth.max(exponent.0.depth),
            Kind::Function(_, arguments) => deepest(arguments),
        }
    }

    fn size(&self) -> u32 {
        let add = |size: u32, part: &Expr| size.saturating_add(part.size());
        let number = |number: &Fraction, neutral| u32::from(*number != neutral);
        match self {
            Kind::Number(_) | Kind::Constant(_) | Kind::Symbol(_) => 1,
            Kind::Sum(sum) => {
                let start = 1 + number(&sum.number, Fraction::ZERO);
                sum.terms.iter().fold(start, |size, (term, factor)| {
                    // A factor makes a product out of a single power.
                    let is_product = matches!(term.kind(), Kind::Product(_));
                    let more = number(factor, Fraction::ONE) * if is_product { 1 } else { 2 };
                    add(size.saturating_add(more), term)
                })
            }
            Kind::Product(product) => {
                product.factors.iter().fold(1 + number(&product.number, Fraction::ONE), add)
            }
            Kind::Power(base, exponent) => add(add(1, base), exponent),
            Kind::Function(_, arguments) => arguments.iter().fold(1, add),
        }
    }

    /// The same number for equal expressions, on every machine.
    fn hash(&self) -> u64 {
        match self {
            Kind::Number(number) => mix(1, hash_number(number)),
            Kind::Constant(constant) => mix(2, *constant as u64),
            Kind::Symbol(symbol) => mix(hash_text(3, &symbol.name), symbol.facts.bits()),
            Kind::Sum(sum) => mix(mix(4, hash_number(&sum.number)), sum.hash_terms()),
            Kind::Product(product) => {
                let start = mix(5, hash_number(&product.number));
                product.factors.iter().fold(start, |hash, factor| mix(hash, factor.0.hash))
            }
            Kind::Power(base, exponent) => mix(mix(6, base.0.hash), exponent.0.hash),
            Kind::Function(name, arguments) => {
                arguments.iter().fold(hash_text(7, name), |hash, part| mix(hash, part.0.hash))
            }
        }
    }
}

impl Sum {
    fn hash_terms(&self) -> u64 {
        self.terms
            .iter()
            .fold(0, |hash, (term, factor)| mix(mix(hash, term.0.hash), hash_number(factor)))
    }
}

/// Puts one more word into a hash. The constants are those of splitmix64 (Steele, Lea and Flood, "Fast
/// splittable pseudorandom number generators", 2014).
fn mix(hash: u64, word: u64) -> u64 {
    let mut z = hash.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ word;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn hash_text(start: u64, text: &str) -> u64 {
    text.bytes().fold(start, |hash, byte| mix(hash, u64::from(byte)))
}

fn hash_integer(n: &Integer) -> u64 {
    n.with_digits(|is_negative, digits| {
        digits.iter().fold(u64::from(is_negative), |hash, &digit| mix(hash, digit))
    })
}

fn hash_number(x: &Fraction) -> u64 {
    let above = hash_integer(x.numerator());
    if x.denominator().is_one() { above } else { mix(above, hash_integer(x.denominator())) }
}

impl PartialEq for Expr {
    fn eq(&self, other: &Expr) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
            || (self.0.hash == other.0.hash && self.0.kind == other.0.kind)
    }
}

impl Eq for Expr {}

/// An order that is fast to find and the same everywhere, but means nothing to a reader. The order in which
/// terms are printed is another one.
impl Ord for Expr {
    fn cmp(&self, other: &Expr) -> Ordering {
        if Arc::ptr_eq(&self.0, &other.0) {
            return Ordering::Equal;
        }
        self.0.hash.cmp(&other.0.hash).then_with(|| self.0.kind.cmp(&other.0.kind))
    }
}

impl PartialOrd for Expr {
    fn partial_cmp(&self, other: &Expr) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for Expr {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.hash);
    }
}
