//! Reads expressions from text, in the notation of Python and SymPy.

use crate::functions::call;
use crate::node::{Constant, Expr};
use crate::sum::Terms;
use chumsky::prelude::*;
use logos::Logos;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};

/// Each bracket, sign or power inside another one takes a piece of the stack while the text is read.
const DEEPEST: usize = 100;

#[derive(Logos, Clone, Copy, PartialEq, Debug)]
#[logos(skip r"[ \t\r\n]+")]
enum Token<'s> {
    #[regex(r"[0-9]+")]
    Whole(&'s str),
    /// Digits in brackets are repeated for ever: `.1[6]` is 1/6.
    #[regex(r"([0-9]+\.[0-9]*|\.[0-9]+)([eE][+-]?[0-9]+)?|[0-9]+[eE][+-]?[0-9]+|[0-9]*\.[0-9]*\[[0-9]+\]")]
    Decimal(&'s str),
    #[regex(r"[\p{XID_Start}_]\p{XID_Continue}*")]
    Name(&'s str),
    #[token("**")]
    #[token("^")]
    Power,
    #[token("*")]
    Times,
    #[token("/")]
    Over,
    #[token("+")]
    Plus,
    #[token("-")]
    Minus,
    #[token("!")]
    Factorial,
    #[token("(")]
    Open,
    #[token(")")]
    Close,
    #[token(",")]
    Comma,
    /// Signs that SymPy understands and Sorrel doesn't yet: logic, comparisons and remainders.
    #[regex("&|\\||~|%|[<>]=?|[=!]=")]
    Later(&'s str),
}

/// What a text says, before anything is made simpler.
#[derive(Clone, Debug)]
enum Tree<'s> {
    Whole(&'s str),
    Decimal(&'s str),
    Name(&'s str),
    Call(&'s str, Vec<Tree<'s>>),
    /// Terms, and whether there is a minus in front of each.
    Sum(Vec<(bool, Tree<'s>)>),
    /// Factors, and whether there is a fraction line in front of each.
    Product(Vec<(bool, Tree<'s>)>),
    Power(Box<[Tree<'s>; 2]>),
}

/// A first part and more of them, each with a mark. The first part alone is itself.
fn joined<'s>(
    first: Tree<'s>,
    more: Vec<(bool, Tree<'s>)>,
    join: fn(Vec<(bool, Tree<'s>)>) -> Tree<'s>,
) -> Tree<'s> {
    if more.is_empty() {
        return first;
    }
    join(std::iter::once((false, first)).chain(more).collect())
}

/// `sum = product (("+" | "-") product)*`, `product = signed (("*" | "/") signed)*`,
/// `signed = ("+" | "-") signed | power`, `power = atom "!"* ("**" signed)?`, and an atom is a number, a
/// name, a call or a sum in brackets.
fn grammar<'t, 's: 't>() -> impl Parser<'t, &'t [Token<'s>], Tree<'s>> {
    recursive(|sum| {
        let arguments = sum.clone().separated_by(just(Token::Comma)).collect::<Vec<_>>();
        let arguments = arguments.delimited_by(just(Token::Open), just(Token::Close));
        let name = select! { Token::Name(name) => name };
        let atom = choice((
            select! { Token::Whole(text) => Tree::Whole(text), Token::Decimal(text) => Tree::Decimal(text) },
            name.then(arguments).map(|(name, arguments)| Tree::Call(name, arguments)),
            name.map(Tree::Name),
            sum.delimited_by(just(Token::Open), just(Token::Close)),
        ));
        let atom = atom.foldl(just(Token::Factorial).repeated(), |inside, _| {
            Tree::Call("factorial", vec![inside])
        });
        let sign = select! { Token::Plus => false, Token::Minus => true };
        let signed = recursive(|signed| {
            let power = just(Token::Power).ignore_then(signed.clone()).or_not();
            let power = atom.then(power).map(|parts| match parts {
                (base, Some(exponent)) => Tree::Power(Box::new([base, exponent])),
                (base, None) => base,
            });
            choice((sign.then(signed).map(|part| Tree::Sum(vec![part])), power))
        });
        let line = select! { Token::Times => false, Token::Over => true };
        let product = signed
            .clone()
            .then(line.then(signed).repeated().collect())
            .map(|(first, more)| joined(first, more, Tree::Product));
        product
            .clone()
            .then(sign.then(product).repeated().collect())
            .map(|(first, more)| joined(first, more, Tree::Sum))
    })
}

/// How many levels of brackets, signs and powers are open at once in the worst place.
fn depth(tokens: &[Token<'_>]) -> usize {
    let (mut open, mut here, mut deepest, mut after_value) = (Vec::new(), 0, 0, false);
    for token in tokens {
        match token {
            Token::Open => {
                open.push(here);
                here += 1;
            }
            Token::Close => here = open.pop().unwrap_or(0),
            Token::Power => here += 1,
            Token::Plus | Token::Minus if !after_value => here += 1,
            // A sign, a dot or a fraction line between two parts ends what was open since the last bracket.
            Token::Plus | Token::Minus | Token::Times | Token::Over | Token::Comma => {
                here = open.last().map_or(0, |outside| outside + 1);
            }
            _ => {}
        }
        after_value = !matches!(
            token,
            Token::Open
                | Token::Power
                | Token::Plus
                | Token::Minus
                | Token::Times
                | Token::Over
                | Token::Comma
        );
        deepest = deepest.max(here);
    }
    deepest
}

/// `1.25e-3` or `.1[6]` as a fraction. A short text can stand for a number that fills the memory.
fn decimal(text: &str, limits: &Limits) -> Result<Fraction> {
    let (text, exponent) = text.split_once(['e', 'E']).unwrap_or((text, "0"));
    let (text, repeated) = text.trim_end_matches(']').split_once('[').unwrap_or((text, ""));
    let (whole, places) = text.split_once('.').unwrap_or((text, ""));
    let digits = |text: &str| match text {
        "" => Ok(Integer::ZERO),
        _ => Integer::from_text(text, limits),
    };
    let ten_to = |count: usize| Integer::from(10).power_within(count as u64, limits);
    let mut number = Fraction::new(digits(&format!("{whole}{places}"))?, ten_to(places.len())?)?;
    if !repeated.is_empty() {
        let below = (&ten_to(repeated.len())? - &Integer::ONE) * ten_to(places.len())?;
        number = &number + &Fraction::new(digits(repeated)?, below)?;
    }
    let too_long = |_| Error::unsupported(format!("the exponent {exponent}"));
    let exponent = exponent.parse::<i32>().map_err(too_long)?;
    let power = Fraction::from(ten_to(exponent.unsigned_abs() as usize)?);
    number.multiply(&if exponent < 0 { power.inverse()? } else { power }, limits)
}

/// The error for a rounded number, with a hint how to write it. A long one gets no hint, because it
/// would take minutes to write out what `1e30000000` stands for.
fn rounded(text: &str) -> Error {
    let short = Limits::none().with_bytes(100);
    let code = decimal(text, &short).and_then(|number| Expr::number(number).to_code());
    let hint = code.map_or(String::new(), |code| format!(". Write {code} instead"));
    Error::invalid(format!("{text} is a rounded number, and expressions are exact{hint}"))
}

/// What the names in a text stand for.
pub struct Names<'n> {
    /// Asked first for every name. `None` means that the name has its usual meaning.
    pub meaning: &'n dyn Fn(&str) -> Option<Expr>,
    /// Whether a number such as 0.1 is read as the fraction 1/10. If not, it is refused.
    pub decimals_are_exact: bool,
    /// When to give up.
    pub limits: &'n Limits,
}

impl Names<'_> {
    fn evaluate(&self, tree: &Tree<'_>) -> Result<Expr> {
        match tree {
            Tree::Whole(text) => Ok(Expr::integer(Integer::from_text(text, self.limits)?)),
            // With digits that are repeated for ever, nothing was rounded.
            Tree::Decimal(text) if self.decimals_are_exact || text.contains('[') => {
                decimal(text, self.limits).map(Expr::number)
            }
            Tree::Decimal(text) => Err(rounded(text)),
            Tree::Name(name) => self.name(name),
            Tree::Call(name, arguments) => {
                let arguments = arguments.iter().map(|argument| self.evaluate(argument));
                call(name, &arguments.collect::<Result<Vec<_>>>()?, self.limits)
            }
            Tree::Sum(parts) => {
                let mut terms = Terms::default();
                for (is_negative, part) in parts {
                    let sign = if *is_negative { -Fraction::ONE } else { Fraction::ONE };
                    terms.add(&self.evaluate(part)?, &sign)?;
                }
                terms.finish()
            }
            Tree::Product(parts) => {
                let mut product = Expr::integer(1);
                for (is_below, part) in parts {
                    let part = self.evaluate(part)?;
                    product =
                        if *is_below { product.over(&part)? } else { product.times(&part)? };
                }
                Ok(product)
            }
            Tree::Power(parts) => {
                self.evaluate(&parts[0])?.power(&self.evaluate(&parts[1])?, self.limits)
            }
        }
    }

    fn name(&self, name: &str) -> Result<Expr> {
        if let Some(meaning) = (self.meaning)(name) {
            return Ok(meaning);
        }
        match name {
            "pi" => Ok(Expr::constant(Constant::Pi)),
            "E" => Ok(Expr::constant(Constant::E)),
            "I" => Ok(Expr::constant(Constant::I)),
            _ if OTHER_NAMES.contains(&name) => Err(Error::unsupported(format!(
                "{name}, which has a meaning of its own in SymPy. As a symbol it has to be given in locals"
            ))),
            _ => Ok(Expr::symbol(name)),
        }
    }
}

/// Names that aren't symbols in SymPy, and that aren't there yet.
const OTHER_NAMES: [&str; 10] =
    ["oo", "zoo", "nan", "S", "N", "O", "Q", "GoldenRatio", "EulerGamma", "Catalan"];

impl Expr {
    /// Reads an expression in the notation of Python.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// assert_eq!(Expr::read("(x + 1)*(x + 1)/2^3", &Limits::none())?.to_string(), "(x + 1)**2/8");
    /// assert!(Expr::read("x***2", &Limits::none()).is_err());
    /// assert!(Expr::read("x < 2", &Limits::none()).is_err());
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn read(text: &str, limits: &Limits) -> Result<Expr> {
        Expr::read_with(text, &Names { meaning: &|_| None, decimals_are_exact: false, limits })
    }

    /// The same, where the caller says what some of the names stand for.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::{Expr, Names};
    /// let limits = &Limits::none();
    /// let meaning = |name: &str| (name == "a").then(|| Expr::integer(5));
    /// let names = Names { meaning: &meaning, decimals_are_exact: true, limits };
    /// assert_eq!(Expr::read_with("a + 0.5", &names)?.to_string(), "11/2");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn read_with(text: &str, names: &Names<'_>) -> Result<Expr> {
        let refuse = || {
            let start: String = text.chars().take(80).collect();
            Error::invalid(format!("could not parse {start:?}"))
        };
        let tokens = Token::lexer(text).collect::<std::result::Result<Vec<_>, _>>();
        let tokens = tokens.map_err(|()| refuse())?;
        if let Some(Token::Later(sign)) = tokens.iter().find(|x| matches!(x, Token::Later(_))) {
            return Err(Error::unsupported(format!("the sign {sign} in a text")));
        }
        if depth(&tokens) > DEEPEST {
            let what =
                format!("text with more than {DEEPEST} brackets, signs or powers in each other");
            return Err(Error::unsupported(what));
        }
        let tree = grammar().parse(&tokens[..]).into_result().map_err(|_| refuse())?;
        names.evaluate(&tree)
    }
}
