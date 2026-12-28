//! Roots of numbers in their simple form: `sqrt(12)` is `2*sqrt(3)`, and `sqrt(2)*sqrt(3)` is `sqrt(6)`.
//!
//! The rules are those of `Integer._eval_power` in SymPy's `core/numbers.py` and of `Mul.flatten` in
//! `core/mul.py` (Copyright 2006-2023 SymPy Development Team, BSD licence).

use crate::node::{Constant, Expr, Kind};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};

/// Prime factors up to here are looked for. A square of a larger prime stays under its root unless the rest
/// of the number is a power of one number.
const LARGEST_FACTOR: i64 = 1 << 15;

/// A product of roots of numbers.
#[derive(Default)]
pub(crate) struct Roots {
    /// The exponent of -1. The square root of -1 is `I`.
    minus_one: Option<Fraction>,
    /// Positive numbers with their exponents.
    roots: Vec<(Integer, Fraction)>,
}

fn half() -> Fraction {
    Fraction::from_reduced_parts(Integer::ONE, Integer::from(2))
}

/// The whole part of an exponent, rounded down, and the rest.
fn split(exponent: &Fraction) -> (Integer, Fraction) {
    let whole = exponent.floor();
    let rest = exponent - &Fraction::from(whole.clone());
    (whole, rest)
}

/// A whole power, also a negative one.
pub(crate) fn whole_power(
    base: &Fraction,
    exponent: &Integer,
    limits: &Limits,
) -> Result<Fraction> {
    let is_unit = base.is_zero() || base.abs() == Fraction::ONE;
    let size = match exponent.abs().to_u64() {
        Some(size) => size,
        // For 0, 1 and -1 it only matters whether the exponent is even.
        None if is_unit => 2 + u64::from(!exponent.is_even()),
        None => return Err(Error::unsupported(format!("a number like ({base})**({exponent})"))),
    };
    let inverse = if exponent.is_negative() { base.inverse()? } else { base.clone() };
    inverse.power_within(size, limits)
}

/// Small prime factors with their exponents, and what is left as a power of one more number.
fn factors(n: &Integer, limits: &Limits) -> Result<Vec<(Integer, u64)>> {
    let (mut rest, mut result) = (n.clone(), Vec::new());
    let odd = (3..LARGEST_FACTOR).step_by(2);
    for candidate in std::iter::once(2).chain(odd).map(Integer::from) {
        if &candidate * &candidate > rest {
            break;
        }
        limits.check()?;
        let mut count = 0;
        while let Some(quotient) = rest.checked_quotient(&candidate) {
            (rest, count) = (quotient, count + 1);
        }
        if count > 0 {
            result.push((candidate, count));
        }
    }
    if !rest.is_one() {
        result.push(as_power(rest, limits)?);
    }
    Ok(result)
}

/// A number without small factors as a power of a smaller number, with the largest exponent there is.
fn as_power(n: Integer, limits: &Limits) -> Result<(Integer, u64)> {
    let longest = (n.bits() / LARGEST_FACTOR.trailing_zeros() as usize) as u64;
    for degree in (2..=longest).rev() {
        if let (root, true) = n.root(degree, limits)? {
            return Ok((root, degree));
        }
    }
    Ok((n, 1))
}

/// Takes out of `base**exponent` what is a number, for a positive base and an exponent between 0 and 1. The
/// rest are roots that can't be made simpler.
fn take_out(
    base: &Integer,
    exponent: &Fraction,
    limits: &Limits,
) -> Result<(Integer, Vec<(Integer, Fraction)>)> {
    if let Some(number) = whole_root(base, exponent, limits)? {
        return Ok((number, Vec::new()));
    }
    let below = exponent.denominator();
    let (mut number, mut roots, mut rest) = (Integer::ONE, Vec::new(), Vec::new());
    for (prime, count) in factors(base, limits)? {
        let (whole, part) = (&Integer::from(count) * exponent.numerator()).div_rem(below)?;
        if let Some(whole) = whole.to_u64() {
            number = number.multiply(&prime.power_within(whole, limits)?, limits)?;
        }
        if part.is_zero() {
            continue;
        }
        if part.gcd(below).is_one() {
            rest.push((prime, part));
        } else {
            roots.push((prime, Fraction::new(part, below.clone())?));
        }
    }
    if !rest.is_empty() {
        let (together, common) = one_power(rest, limits)?;
        roots.push((together, Fraction::new(common, below.clone())?));
    }
    Ok((number, roots))
}

/// `8**(2/3)` is the whole number 4.
fn whole_root(base: &Integer, exponent: &Fraction, limits: &Limits) -> Result<Option<Integer>> {
    let (above, below) = (exponent.numerator().to_u64(), exponent.denominator().to_u64());
    let (Some(above), Some(degree)) = (above, below) else { return Ok(None) };
    match base.root(degree, limits)? {
        (root, true) => root.power_within(above, limits).map(Some),
        _ => Ok(None),
    }
}

/// A product of powers as one power: `2**4*3**6` is `108**2`.
fn one_power(powers: Vec<(Integer, Integer)>, limits: &Limits) -> Result<(Integer, Integer)> {
    let common = powers.iter().fold(Integer::ZERO, |all, (_, count)| all.gcd(count));
    let mut together = Integer::ONE;
    for (base, count) in powers {
        let count = count.exact_quotient(&common).to_u64().unwrap_or(0);
        together = together.multiply(&base.power_within(count, limits)?, limits)?;
    }
    Ok((together, common))
}

/// Multiplies a base to the ones that have the same exponent.
fn put_together(groups: &mut Vec<(Integer, Fraction)>, base: Integer, exponent: Fraction) {
    match groups.iter_mut().find(|(_, other)| *other == exponent) {
        Some((product, _)) => *product = &*product * &base,
        None => groups.push((base, exponent)),
    }
}

impl Roots {
    pub(crate) fn multiply_by_i(&mut self) {
        self.multiply(&-Fraction::ONE, &half());
    }

    /// Multiplies with a number to a power that isn't whole.
    pub(crate) fn multiply(&mut self, base: &Fraction, exponent: &Fraction) {
        if base.is_negative() {
            let total =
                self.minus_one.take().map_or_else(|| exponent.clone(), |old| &old + exponent);
            self.minus_one = Some(total);
        }
        let below = -exponent.clone();
        for (part, exponent) in [(base.numerator(), exponent), (base.denominator(), &below)] {
            if part.compare_sizes(&Integer::ONE).is_ne() {
                self.roots.push((part.abs(), exponent.clone()));
            }
        }
    }

    /// The product as a number and factors that are no numbers.
    pub(crate) fn finish(self, limits: &Limits) -> Result<(Fraction, Vec<Expr>)> {
        if self.roots.is_empty() && self.minus_one.is_none() {
            return Ok((Fraction::ONE, Vec::new()));
        }
        let (mut number, roots) = make_coprime(self.roots, limits)?;
        let mut simple: Vec<(Integer, Fraction)> = Vec::new();
        for (base, exponent) in roots {
            let (whole, parts) = take_out(&base, &exponent, limits)?;
            number = &number * &Fraction::from(whole);
            for (base, exponent) in parts {
                put_together(&mut simple, base, exponent);
            }
        }
        let mut factors = Vec::new();
        let (whole, rest) = split(&self.minus_one.unwrap_or(Fraction::ZERO));
        if !whole.is_even() {
            number = -number;
        }
        if rest == half() {
            factors.push(Expr::constant(Constant::I));
        } else if !rest.is_zero() {
            // (-1)**(1/3) * 2**(1/3) is (-2)**(1/3).
            match simple.iter_mut().find(|(_, exponent)| *exponent == rest) {
                Some((base, _)) => *base = -&*base,
                None => simple.push((Integer::from(-1), rest)),
            }
        }
        for (base, exponent) in simple {
            let (base, exponent) = (Expr::integer(base), Expr::number(exponent));
            factors.push(Expr::from_kind(Kind::Power(base, exponent))?);
        }
        Ok((number, factors))
    }
}

/// Adds the exponents of equal bases, multiplies bases with equal exponents, and takes out whole powers.
fn gather(
    mut roots: Vec<(Integer, Fraction)>,
    limits: &Limits,
) -> Result<(Fraction, Vec<(Integer, Fraction)>)> {
    roots.sort_by(|(a, _), (b, _)| a.cmp(b));
    roots.dedup_by(|(base, exponent), (kept, total)| {
        let is_same = base == kept;
        if is_same {
            *total = &*total + exponent;
        }
        is_same
    });
    let (mut number, mut groups) = (Fraction::ONE, Vec::new());
    for (base, exponent) in roots {
        let (whole, rest) = split(&exponent);
        let power = whole_power(&Fraction::from(base.clone()), &whole, limits)?;
        number = number.multiply(&power, limits)?;
        if !rest.is_zero() && !base.is_one() {
            put_together(&mut groups, base, rest);
        }
    }
    Ok((number, groups))
}

/// Splits bases that have a common factor, until none has: `2**(1/2) * 6**(1/3)` is `2**(5/6) * 3**(1/3)`.
fn make_coprime(
    mut roots: Vec<(Integer, Fraction)>,
    limits: &Limits,
) -> Result<(Fraction, Vec<(Integer, Fraction)>)> {
    let mut number = Fraction::ONE;
    loop {
        let (more, groups) = gather(roots, limits)?;
        number = number.multiply(&more, limits)?;
        roots = groups;
        let pairs = (0..roots.len()).flat_map(|b| (0..b).map(move |a| (a, b)));
        let mut common = pairs.map(|(a, b)| (a, b, roots[a].0.gcd(&roots[b].0)));
        let Some((a, b, common)) = common.find(|(_, _, common)| !common.is_one()) else {
            return Ok((number, roots));
        };
        let exponent = &roots[a].1 + &roots[b].1;
        for place in [a, b] {
            roots[place].0 = roots[place].0.exact_quotient(&common);
        }
        roots.push((common, exponent));
    }
}

/// A number to a power that isn't whole.
pub(crate) fn root_of_number(
    base: &Fraction,
    exponent: &Fraction,
    limits: &Limits,
) -> Result<Expr> {
    let mut roots = Roots::default();
    roots.multiply(base, exponent);
    let (number, factors) = roots.finish(limits)?;
    Expr::product(&[Expr::number(number), Expr::product(&factors, limits)?], limits)
}
