//! What is known about the number that an expression stands for: whether it is real, whole, positive, ...
//!
//! The rules between these facts are those of SymPy's `core/assumptions.py` (Copyright 2006-2023 SymPy
//! Development Team, BSD licence), without the ones about infinite numbers.

use crate::node::{Constant, Expr, Kind};
use sorrel_base::{Error, Result};
use sorrel_int::Fraction;

const COMPLEX: u32 = 1 << 0;
const REAL: u32 = 1 << 1;
const RATIONAL: u32 = 1 << 2;
const INTEGER: u32 = 1 << 3;
const EVEN: u32 = 1 << 4;
const ODD: u32 = 1 << 5;
const POSITIVE: u32 = 1 << 6;
const NEGATIVE: u32 = 1 << 7;
const ZERO: u32 = 1 << 8;
const PRIME: u32 = 1 << 9;
const COMPOSITE: u32 = 1 << 10;
const IMAGINARY: u32 = 1 << 11;

/// The opposite of these facts. It sits in the upper half of the same word.
const fn no(facts: u32) -> u32 {
    facts << 16
}

const NAMES: [(&str, u32); 12] = [
    ("complex", COMPLEX),
    ("real", REAL),
    ("rational", RATIONAL),
    ("integer", INTEGER),
    ("even", EVEN),
    ("odd", ODD),
    ("positive", POSITIVE),
    ("negative", NEGATIVE),
    ("zero", ZERO),
    ("prime", PRIME),
    ("composite", COMPOSITE),
    ("imaginary", IMAGINARY),
];

/// Names for "a real number, but not ...".
const REAL_BUT_NOT: [(&str, u32); 5] = [
    ("nonnegative", NEGATIVE),
    ("nonpositive", POSITIVE),
    ("nonzero", ZERO),
    ("noninteger", INTEGER),
    ("irrational", RATIONAL),
];

/// When everything on the left holds, everything on the right does too.
const RULES: [(u32, u32); 24] = [
    (INTEGER, RATIONAL),
    (RATIONAL, REAL),
    (REAL, COMPLEX | no(IMAGINARY)),
    (IMAGINARY, COMPLEX | no(REAL)),
    (EVEN, INTEGER | no(ODD)),
    (ODD, INTEGER | no(EVEN) | no(ZERO)),
    (INTEGER | no(EVEN), ODD),
    (INTEGER | no(ODD), EVEN),
    (ZERO, EVEN | no(POSITIVE) | no(NEGATIVE)),
    (POSITIVE, REAL | no(NEGATIVE) | no(ZERO)),
    (NEGATIVE, REAL | no(POSITIVE) | no(ZERO)),
    (REAL | no(ZERO) | no(NEGATIVE), POSITIVE),
    (REAL | no(ZERO) | no(POSITIVE), NEGATIVE),
    (REAL | no(POSITIVE) | no(NEGATIVE), ZERO),
    (PRIME, INTEGER | POSITIVE | no(COMPOSITE)),
    (COMPOSITE, INTEGER | POSITIVE | no(PRIME)),
    (EVEN | POSITIVE | no(COMPOSITE), PRIME),
    (no(COMPLEX), no(REAL) | no(IMAGINARY)),
    (no(REAL), no(RATIONAL) | no(POSITIVE) | no(NEGATIVE)),
    (no(RATIONAL), no(INTEGER)),
    (no(INTEGER), no(EVEN) | no(ODD) | no(PRIME) | no(COMPOSITE)),
    (no(EVEN), no(ZERO)),
    (no(POSITIVE), no(PRIME) | no(COMPOSITE)),
    (INTEGER | POSITIVE | no(PRIME) | EVEN, COMPOSITE),
];

/// What is known about a number. Each fact is true, false or unknown.
///
/// ```
/// use sorrel_expr::Facts;
/// let even = Facts::new(&[("even", true)])?;
/// assert_eq!(even.is("integer"), Some(true));
/// assert_eq!(even.is("odd"), Some(false));
/// assert_eq!(even.is("positive"), None);
/// # Ok::<(), sorrel_base::Error>(())
/// ```
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Facts(u32);

impl Facts {
    /// Facts by their names, and everything that follows from them.
    ///
    /// ```
    /// use sorrel_expr::Facts;
    /// let facts = Facts::new(&[("integer", true), ("nonnegative", true)])?;
    /// assert_eq!(facts.is("negative"), Some(false));
    /// assert!(Facts::new(&[("positive", true), ("real", false)]).is_err());
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn new(given: &[(&str, bool)]) -> Result<Facts> {
        let mut facts = 0;
        for (name, holds) in given {
            facts |= find(name, *holds)
                .ok_or_else(|| Error::unsupported(format!("the assumption {name}={holds}")))?;
        }
        let facts = Facts::closed(facts);
        if facts.0 & (facts.0 >> 16) & 0xffff != 0 {
            let names: Vec<&str> = given.iter().map(|(name, _)| *name).collect();
            return Err(Error::invalid(format!("no number is all of this: {}", names.join(", "))));
        }
        Ok(facts)
    }

    /// Whether something holds, if that is known. The names are those that [`Facts::new`] knows.
    ///
    /// ```
    /// use sorrel_expr::Facts;
    /// assert_eq!(Facts::new(&[("positive", true)])?.is("nonzero"), Some(true));
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn is(self, name: &str) -> Option<bool> {
        if let Some((_, bit)) = NAMES.iter().find(|(known, _)| *known == name) {
            return self.look(*bit);
        }
        let (_, but_not) = REAL_BUT_NOT.iter().find(|(known, _)| *known == name)?;
        match (self.look(REAL), self.look(*but_not)) {
            (Some(true), Some(other)) => Some(!other),
            (Some(false), _) | (_, Some(true)) => Some(false),
            _ => None,
        }
    }

    /// Everything that is known as names and answers.
    ///
    /// ```
    /// use sorrel_expr::Facts;
    /// assert!(Facts::new(&[("zero", true)])?.list().contains(&("even", true)));
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn list(self) -> Vec<(&'static str, bool)> {
        let names = NAMES.iter().chain(&REAL_BUT_NOT).map(|(name, _)| *name);
        names.filter_map(|name| Some((name, self.is(name)?))).collect()
    }

    pub(crate) fn bits(self) -> u64 {
        u64::from(self.0)
    }

    fn look(self, bit: u32) -> Option<bool> {
        if self.0 & bit != 0 {
            Some(true)
        } else if self.0 & no(bit) != 0 {
            Some(false)
        } else {
            None
        }
    }

    fn has(self, facts: u32) -> bool {
        self.0 & facts == facts
    }

    /// Adds everything that follows.
    fn closed(mut facts: u32) -> Facts {
        loop {
            let holds = |rule: &&(u32, u32)| facts & rule.0 == rule.0;
            let more = RULES.iter().filter(holds).fold(facts, |all, rule| all | rule.1);
            if more == facts {
                return Facts(facts);
            }
            facts = more;
        }
    }
}

fn find(name: &str, holds: bool) -> Option<u32> {
    if let Some((_, bit)) = NAMES.iter().find(|(known, _)| *known == name) {
        return Some(if holds { *bit } else { no(*bit) });
    }
    let (_, but_not) = REAL_BUT_NOT.iter().find(|(known, _)| *known == name)?;
    holds.then_some(REAL | no(*but_not))
}

/// The facts that a sum, a product or a power has only if all its parts have them.
const WHOLE_FAMILY: u32 = COMPLEX | REAL | RATIONAL | INTEGER;

/// Which signs are possible for real numbers: negative, zero and positive.
fn signs(facts: Facts) -> impl Iterator<Item = i32> {
    let possible = [(NEGATIVE, -1), (ZERO, 0), (POSITIVE, 1)];
    possible.into_iter().filter(move |(bit, _)| !facts.has(no(*bit))).map(|(_, sign)| sign)
}

/// What the signs say about a number that is the result of combining two others.
fn combine_signs(a: Facts, b: Facts, signs_of: impl Fn(i32, i32) -> &'static [i32]) -> u32 {
    let mut impossible = no(NEGATIVE) | no(ZERO) | no(POSITIVE);
    for x in signs(a) {
        for sign in signs(b).flat_map(|y| signs_of(x, y)) {
            impossible &= !no([NEGATIVE, ZERO, POSITIVE][(sign + 1) as usize]);
        }
    }
    impossible
}

fn of_sum(a: Facts, b: Facts) -> Facts {
    let mut facts = a.0 & b.0 & WHOLE_FAMILY;
    if facts & REAL != 0 {
        facts |= combine_signs(a, b, |x, y| match x + y {
            0 if x != 0 => &[-1, 0, 1],
            total => [&[-1], &[0], &[1]][(total.signum() + 1) as usize],
        });
    }
    if (a.has(EVEN) && b.has(EVEN)) || (a.has(ODD) && b.has(ODD)) {
        facts |= EVEN;
    }
    if (a.has(EVEN) && b.has(ODD)) || (a.has(ODD) && b.has(EVEN)) {
        facts |= ODD;
    }
    // One part that isn't whole can't be made up for by others that are.
    for family in [REAL, RATIONAL, INTEGER] {
        let differ = |a: Facts, b: Facts| a.has(family) && b.has(COMPLEX | no(family));
        if differ(a, b) || differ(b, a) {
            facts |= no(family);
        }
    }
    Facts::closed(facts)
}

fn of_product(a: Facts, b: Facts) -> Facts {
    let mut facts = a.0 & b.0 & WHOLE_FAMILY;
    if facts & REAL != 0 {
        facts |= combine_signs(a, b, |x, y| [&[-1], &[0], &[1]][(x * y + 1) as usize]);
    }
    if facts & INTEGER != 0 {
        if a.has(EVEN) || b.has(EVEN) {
            facts |= EVEN;
        } else if a.has(ODD) && b.has(ODD) {
            facts |= ODD;
        }
    }
    let not_zero = |facts: Facts, family: u32| facts.has(family | no(ZERO));
    for (a, b) in [(a, b), (b, a)] {
        if not_zero(a, RATIONAL) && b.has(REAL | no(RATIONAL)) {
            facts |= no(RATIONAL);
        }
        if not_zero(a, REAL) && b.has(IMAGINARY) {
            facts |= IMAGINARY;
        }
        if not_zero(a, REAL) && b.has(COMPLEX | no(REAL)) {
            facts |= no(REAL);
        }
    }
    if a.has(IMAGINARY) && b.has(IMAGINARY) {
        facts |= REAL | no(ZERO);
    }
    Facts::closed(facts)
}

fn of_power(base: &Expr, exponent: &Expr) -> Facts {
    let (b, e) = (base.facts(), exponent.facts());
    let mut facts = 0;
    // A negative power of zero is no number at all.
    let is_finite = e.has(REAL | no(NEGATIVE)) || b.has(no(ZERO));
    if is_finite && e.has(INTEGER) {
        facts |= b.0 & (COMPLEX | REAL | RATIONAL);
        if e.has(no(NEGATIVE)) {
            facts |= b.0 & INTEGER;
        }
        if e.has(POSITIVE) {
            facts |= b.0 & (EVEN | ODD | ZERO);
        }
        facts |= b.0 & no(ZERO);
        if b.has(REAL) && e.has(EVEN) {
            facts |= no(NEGATIVE);
        }
        if e.has(ODD) {
            facts |= b.0 & (POSITIVE | NEGATIVE | no(POSITIVE) | no(NEGATIVE));
        }
    }
    if b.has(POSITIVE) && e.has(REAL) {
        facts |= POSITIVE;
    }
    if is_finite && b.has(REAL | no(NEGATIVE)) && e.has(REAL) {
        facts |= REAL | no(NEGATIVE);
    }
    // The root of a number stays a root only if it isn't rational.
    if base.as_number().is_some() && e.has(RATIONAL | no(INTEGER)) {
        facts |= COMPLEX | if b.has(POSITIVE) { no(RATIONAL) } else { no(REAL) };
    }
    Facts::closed(facts)
}

fn of_number(x: &Fraction) -> Facts {
    let sign = if x.is_zero() {
        ZERO
    } else if x.is_negative() {
        NEGATIVE
    } else {
        POSITIVE
    };
    let kind = match x.to_integer() {
        Some(n) if n.is_even() => EVEN,
        Some(_) => ODD,
        None => RATIONAL | no(INTEGER),
    };
    Facts::closed(sign | kind)
}

fn of_function(name: &str, arguments: &[Expr]) -> Facts {
    let all = |facts: u32| arguments.iter().all(|argument| argument.facts().has(facts));
    match name {
        "factorial" if all(INTEGER | no(NEGATIVE)) => Facts::closed(INTEGER | POSITIVE),
        "binomial" if all(INTEGER) => Facts::closed(INTEGER),
        "Abs" => Facts::closed(REAL | no(NEGATIVE)),
        _ => Facts::default(),
    }
}

impl Expr {
    /// What is known about the number that this stands for.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Expr, Facts};
    /// let n = Expr::symbol_with("n", Facts::new(&[("integer", true)])?);
    /// let square = n.power(&Expr::integer(2), &Limits::none())?;
    /// assert_eq!(square.facts().is("nonnegative"), Some(true));
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn facts(&self) -> Facts {
        match self.kind() {
            Kind::Number(number) => of_number(number),
            Kind::Constant(Constant::I) => Facts::closed(IMAGINARY),
            Kind::Constant(_) => Facts::closed(POSITIVE | no(RATIONAL)),
            Kind::Symbol(symbol) => symbol.facts,
            Kind::Sum(sum) => {
                sum.terms.iter().fold(of_number(&sum.number), |facts, (term, factor)| {
                    of_sum(facts, of_product(term.facts(), of_number(factor)))
                })
            }
            Kind::Product(product) => {
                product.factors.iter().fold(of_number(&product.number), |facts, factor| {
                    of_product(facts, factor.facts())
                })
            }
            Kind::Power(base, exponent) => of_power(base, exponent),
            Kind::Function(name, arguments) => of_function(name, arguments),
        }
    }

    /// Whether something is known to hold.
    pub(crate) fn is_known(&self, name: &str) -> bool {
        self.facts().is(name) == Some(true)
    }
}
