//! Functions with a meaning: factorials, binomial coefficients, Fibonacci numbers, absolute values.

use crate::node::{Constant, Expr, Kind};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};

/// Functions that SymPy computes with and that aren't there yet. To take one of them for an unknown function
/// would be wrong.
const LATER: [&str; 34] = [
    "sin",
    "cos",
    "tan",
    "cot",
    "sec",
    "csc",
    "asin",
    "acos",
    "atan",
    "acot",
    "asec",
    "acsc",
    "atan2",
    "sinh",
    "cosh",
    "tanh",
    "coth",
    "sech",
    "csch",
    "asinh",
    "acosh",
    "atanh",
    "log",
    "ln",
    "gamma",
    "erf",
    "zeta",
    "floor",
    "ceiling",
    "sign",
    "re",
    "im",
    "conjugate",
    "O",
];

/// Functions with a meaning that may stay as they are when their arguments aren't numbers.
pub(crate) const KNOWN: [&str; 4] = ["Abs", "binomial", "factorial", "fibonacci"];

/// The value of a function that is given by its name. A name that means nothing stays as it is, as in `f(x)`.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_expr::{Expr, call};
/// let limits = Limits::none();
/// assert_eq!(call("sqrt", &[Expr::integer(9)], &limits)?, Expr::integer(3));
/// assert_eq!(call("f", &[Expr::symbol("x")], &limits)?.to_string(), "f(x)");
/// assert!(call("sin", &[Expr::symbol("x")], &limits).is_err());
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn call(name: &str, arguments: &[Expr], limits: &Limits) -> Result<Expr> {
    match (name, arguments) {
        ("sqrt", [x]) => x.square_root(),
        ("exp", [x]) => Expr::constant(Constant::E).power(x, limits),
        ("Abs", [x]) => absolute(x, limits),
        ("factorial", [n]) => factorial(n, limits),
        ("binomial", [n, k]) => binomial(n, k, limits),
        ("fibonacci", [n]) => match n.as_number().and_then(Fraction::to_integer) {
            Some(n) => fibonacci(small(n)?, limits).map(Expr::integer),
            None => Expr::function(name, vec![n.clone()]),
        },
        ("fibonacci", [n, x]) => match n.as_number().and_then(Fraction::to_integer) {
            Some(n) if !n.is_negative() => fibonacci_polynomial(small(n)?, x, limits),
            _ => Err(Error::unsupported(format!("the Fibonacci polynomial with the number {n}"))),
        },
        ("Integer", [x]) if x.as_number().is_some_and(|x| x.to_integer().is_some()) => {
            Ok(x.clone())
        }
        ("Rational", [x]) if x.as_number().is_some() => Ok(x.clone()),
        ("Rational", [a, b]) if a.as_number().is_some() && b.as_number().is_some() => a.over(b),
        _ if LATER.contains(&name) => Err(Error::unsupported(format!("the function {name}"))),
        _ => Expr::function(name, arguments.to_vec()),
    }
}

/// The number of a place in a sequence.
fn small(n: &Integer) -> Result<i64> {
    n.to_i64()
        .ok_or_else(|| Error::unsupported(format!("the Fibonacci number with the number {n}")))
}

/// The absolute value. What is known about a sign is used, and the rest stays as it is.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_expr::{Expr, absolute};
/// let x = Expr::symbol("x").times(&Expr::integer(-2))?;
/// assert_eq!(absolute(&x, &Limits::none())?.to_string(), "2*Abs(x)");
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn absolute(x: &Expr, limits: &Limits) -> Result<Expr> {
    if x.is_known("nonnegative") {
        return Ok(x.clone());
    }
    if x.is_known("nonpositive") {
        return x.negated();
    }
    match x.kind() {
        Kind::Constant(Constant::I) => Ok(Expr::integer(1)),
        Kind::Product(product) => {
            let mut parts = vec![Expr::number(product.number.abs())];
            let mut unknown = Vec::new();
            for factor in &product.factors {
                match factor.facts().is("nonnegative") {
                    _ if *factor == Expr::constant(Constant::I) => {}
                    Some(_) if factor.is_known("real") => parts.push(absolute(factor, limits)?),
                    _ => unknown.push(factor.clone()),
                }
            }
            if !unknown.is_empty() {
                parts.push(Expr::function("Abs", vec![Expr::from_factors(unknown)?])?);
            }
            Expr::product(&parts, limits)
        }
        _ => Expr::function("Abs", vec![x.clone()]),
    }
}

/// The product of the whole numbers from the first to the last. Halves of similar length are multiplied, so
/// that fast multiplication pays.
fn product_of_range(first: u64, last: u64, limits: &Limits) -> Result<Integer> {
    if first > last {
        return Ok(Integer::ONE);
    }
    if last - first < 8 {
        return Ok((first..=last).map(Integer::from).product());
    }
    let middle = first + (last - first) / 2;
    let lower = product_of_range(first, middle, limits)?;
    lower.multiply(&product_of_range(middle + 1, last, limits)?, limits)
}

/// The whole number that an expression is, if it is one.
fn whole(n: &Expr) -> Option<&Integer> {
    n.as_number().and_then(Fraction::to_integer)
}

/// The factorial. For anything but a number it stays as it is.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_expr::{Expr, factorial};
/// let limits = Limits::none();
/// assert_eq!(factorial(&Expr::integer(6), &limits)?, Expr::integer(720));
/// assert_eq!(factorial(&Expr::symbol("n"), &limits)?.to_string(), "factorial(n)");
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn factorial(n: &Expr, limits: &Limits) -> Result<Expr> {
    match whole(n) {
        Some(number) if number.is_negative() => {
            Err(Error::unsupported(format!("infinity, which factorial({number}) is")))
        }
        Some(number) => {
            let too_large = || Error::unsupported(format!("the digits of factorial({number})"));
            let last = number.to_u64().ok_or_else(too_large)?;
            product_of_range(1, last, limits).map(Expr::integer)
        }
        None => Expr::function("factorial", vec![n.clone()]),
    }
}

/// The binomial coefficient, also for a fraction above. For symbols it stays as it is.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_expr::{Expr, binomial};
/// let limits = Limits::none();
/// assert_eq!(binomial(&Expr::integer(10), &Expr::integer(3), &limits)?, Expr::integer(120));
/// let n = Expr::symbol("n");
/// assert_eq!(binomial(&n, &Expr::integer(2), &limits)?.to_string(), "binomial(n, 2)");
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn binomial(n: &Expr, k: &Expr, limits: &Limits) -> Result<Expr> {
    let Some(below) = whole(k) else {
        return Expr::function("binomial", vec![n.clone(), k.clone()]);
    };
    if below.is_negative() {
        return Ok(Expr::integer(0));
    }
    if below.is_zero() {
        return Ok(Expr::integer(1));
    }
    if below.is_one() {
        return Ok(n.clone());
    }
    let Some(above) = n.as_number() else {
        return Expr::function("binomial", vec![n.clone(), k.clone()]);
    };
    let mut below = below.clone();
    if let Some(above) = above.to_integer().filter(|above| !above.is_negative()) {
        if below > *above {
            return Ok(Expr::integer(0));
        }
        below = below.clone().min(above - &below);
    }
    let too_large = || Error::unsupported(format!("the digits of binomial({n}, {k})"));
    let count = below.to_u64().ok_or_else(too_large)?;
    binomial_of(above, count, limits).map(Expr::number)
}

/// `n*(n - 1)*...*(n - k + 1)/k!`, where n = p/q gives `p*(p - q)*...` over `q**k`.
fn binomial_of(n: &Fraction, k: u64, limits: &Limits) -> Result<Fraction> {
    let above = falling(n.numerator(), n.denominator(), 0, k, limits)?;
    let factorial = product_of_range(1, k, limits)?;
    let below = factorial.multiply(&n.denominator().power_within(k, limits)?, limits)?;
    Fraction::new(above, below)
}

/// The product of `p - i*q` for i from the start to the end, which isn't included.
fn falling(p: &Integer, q: &Integer, start: u64, end: u64, limits: &Limits) -> Result<Integer> {
    limits.check()?;
    if end - start < 8 {
        return Ok((start..end).map(|i| p - &(q * &Integer::from(i))).product());
    }
    let middle = start + (end - start) / 2;
    let first = falling(p, q, start, middle, limits)?;
    first.multiply(&falling(p, q, middle, end, limits)?, limits)
}

/// The n-th Fibonacci number, where the first two are 0 and 1. Each step doubles n, which goes back to
/// Dijkstra, "In honour of Fibonacci", 1978.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_expr::fibonacci;
/// assert_eq!(fibonacci(10, &Limits::none())?, 55);
/// assert_eq!(fibonacci(-10, &Limits::none())?, -55);
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn fibonacci(n: i64, limits: &Limits) -> Result<Integer> {
    let size = n.unsigned_abs();
    let (mut this, mut next) = (Integer::ZERO, Integer::ONE);
    for place in (0..64 - size.leading_zeros()).rev() {
        limits.check()?;
        let twice = &(&next + &next) - &this;
        let even = this.multiply(&twice, limits)?;
        let odd = &this.multiply(&this, limits)? + &next.multiply(&next, limits)?;
        (this, next) = if size >> place & 1 == 0 {
            (even, odd)
        } else {
            let sum = &even + &odd;
            (odd, sum)
        };
    }
    Ok(if n < 0 && n % 2 == 0 { -this } else { this })
}

/// The n-th Fibonacci polynomial, which is the Fibonacci number at 1: the sum of `binomial(n - 1 - k, k)`
/// times `x**(n - 1 - 2*k)`.
fn fibonacci_polynomial(n: i64, x: &Expr, limits: &Limits) -> Result<Expr> {
    let (mut terms, mut coefficient) = (Vec::new(), Integer::ONE);
    for k in 0..(n + 1) / 2 {
        limits.check()?;
        if k > 0 {
            // From binomial(n - k, k - 1) to binomial(n - 1 - k, k).
            let above = Integer::from(n + 1 - 2 * k) * Integer::from(n - 2 * k);
            let below = Integer::from(n - k) * Integer::from(k);
            coefficient = (coefficient * above).exact_quotient(&below);
        }
        let power = x.power(&Expr::integer(n - 1 - 2 * k), limits)?;
        terms.push(power.with_number_inside(&Fraction::from(coefficient.clone()))?);
    }
    Expr::sum(&terms)
}
