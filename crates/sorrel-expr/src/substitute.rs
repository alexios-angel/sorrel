//! Putting one expression in the place of another.
//!
//! What counts as a part of a sum, a product or a power follows `_eval_subs` in SymPy 1.14's `core/add.py`,
//! `core/mul.py` and `core/power.py`. The functions are written anew in Rust, for factors that commute.

use crate::change::fresh_symbol;
use crate::facts::Facts;
use crate::node::{Expr, Kind, Product};
use crate::sum::Terms;
use sorrel_base::{Limits, Result};
use sorrel_int::{Fraction, Integer};
use std::collections::HashMap;

impl Expr {
    /// Replaces one expression by another, everywhere at once. Parts of sums, products and powers are found
    /// too: replacing `x**2` changes `x**6`, and replacing `x*y` changes `x**2*y**2`.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let limits = Limits::none();
    /// let [f, old, new] = ["x**4 + x**2*y + 1", "x**2", "z"].map(|text| Expr::read(text, &limits));
    /// assert_eq!(f?.substitute(&old?, &new?, &limits)?.to_string(), "y*z + z**2 + 1");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn substitute(&self, old: &Expr, new: &Expr, limits: &Limits) -> Result<Expr> {
        if self == old {
            return Ok(new.clone());
        }
        let found = match old.kind() {
            Kind::Number(number) => return self.substitute_number(number, new, limits),
            Kind::Sum(_) => self.substitute_terms(old, new, limits)?,
            Kind::Product(_) => self.substitute_factors(old, new, limits)?,
            Kind::Power(..) => self.substitute_power(old, new, limits)?,
            _ => None,
        };
        if let Some(found) = found {
            return Ok(found);
        }
        let mut change = |part: &Expr| part.substitute(old, new, limits);
        match old.kind() {
            // 2*x is a part of 6*x + 1.
            Kind::Product(_) => self.map_terms(limits, &mut change),
            _ => self.map_parts(limits, &mut change),
        }
    }

    /// Several replacements, one after the other, or all at the same time. At the same time means that nothing
    /// is replaced in what was put in.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let limits = Limits::none();
    /// let [x, y] = ["x", "y"].map(Expr::symbol);
    /// let (f, swap) = (x.over(&y)?, [(x.clone(), y.clone()), (y, x)]);
    /// assert_eq!(f.substitute_all(&swap, false, &limits)?.to_string(), "1");
    /// assert_eq!(f.substitute_all(&swap, true, &limits)?.to_string(), "y/x");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn substitute_all(
        &self,
        pairs: &[(Expr, Expr)],
        at_the_same_time: bool,
        limits: &Limits,
    ) -> Result<Expr> {
        let place = |i: usize| fresh_symbol(i, Facts::default());
        let mut result = self.clone();
        for (i, (old, new)) in pairs.iter().enumerate() {
            let new = if at_the_same_time { &place(i) } else { new };
            result = result.substitute(old, new, limits)?;
        }
        if !at_the_same_time {
            return Ok(result);
        }
        let places: HashMap<Expr, &Expr> =
            pairs.iter().enumerate().map(|(i, (_, new))| (place(i), new)).collect();
        result.replace_symbols(&|symbol| places.get(symbol).map(|new| (*new).clone()), limits)
    }

    /// `2*x + 2` with `2` replaced. The number in `x - 2` counts as well, with its sign.
    fn substitute_number(&self, old: &Fraction, new: &Expr, limits: &Limits) -> Result<Expr> {
        let change = |number: &Fraction| {
            if number == old {
                Ok(new.clone())
            } else if *number == -old.clone() {
                new.negated()
            } else {
                Ok(Expr::number(number.clone()))
            }
        };
        match self.kind() {
            Kind::Number(number) => change(number),
            Kind::Sum(_) => {
                let terms = self.terms()?;
                let terms = terms.iter().map(|term| term.substitute_number(old, new, limits));
                Expr::sum(&terms.collect::<Result<Vec<_>>>()?)
            }
            Kind::Product(product) if product.number != Fraction::ONE => {
                let rest = Expr::from_factors(product.factors.clone())?;
                let rest = rest.substitute_number(old, new, limits)?;
                Expr::product(&[change(&product.number)?, rest], limits)
            }
            _ => self.map_parts(limits, &mut |part| part.substitute_number(old, new, limits)),
        }
    }

    /// `a + b + c` with `b + c` replaced, or with `-b - c` replaced.
    fn substitute_terms(&self, old: &Expr, new: &Expr, limits: &Limits) -> Result<Option<Expr>> {
        let (Kind::Sum(sum), Kind::Sum(old_sum)) = (self.kind(), old.kind()) else {
            return Ok(None);
        };
        for sign in [Fraction::ONE, -Fraction::ONE] {
            let is_there = |(term, factor): &(Expr, Fraction)| {
                let own = sum.terms.binary_search_by(|(other, _)| other.cmp(term));
                own.is_ok_and(|place| sum.terms[place].1 == factor * &sign)
            };
            if !old_sum.terms.iter().all(is_there) {
                continue;
            }
            let mut terms = Terms::default();
            let rest = self.minus(&old.with_number_inside(&sign)?)?;
            terms.add(&rest.substitute(old, new, limits)?, &Fraction::ONE)?;
            terms.add(new, &sign)?;
            return terms.finish().map(Some);
        }
        Ok(None)
    }

    /// `x**2*y**2*z` with `x*y` replaced.
    fn substitute_factors(&self, old: &Expr, new: &Expr, limits: &Limits) -> Result<Option<Expr>> {
        let (Kind::Product(own), Kind::Product(wanted)) = (self.kind(), old.kind()) else {
            return Ok(None);
        };
        if wanted.number.is_negative() {
            // -2*x is a part of -4*x, but not of 4*x.
            if !own.number.is_negative() {
                return Ok(None);
            }
            return self.substitute(&old.negated()?, &new.negated()?, limits).map(Some);
        }
        // x*y is a part of 1/(x*y), too.
        let (above, below) = self.fraction(limits)?;
        let mut whole = self.clone();
        if !below.is_integer_value(1) {
            let below = below.substitute(old, new, limits)?;
            whole = above.substitute(old, new, limits)?.over(&below)?;
        }
        let Kind::Product(product) = whole.kind() else { return Ok(Some(whole)) };
        let Some(count) = product.times_in(wanted)? else {
            return Ok((whole != *self).then_some(whole));
        };
        let used = old.power(&Expr::integer(-&count), limits)?;
        let rest = Expr::product(&[whole, used], limits)?.substitute(old, new, limits)?;
        let power = new.power(&Expr::integer(count), limits)?;
        Expr::product(&[power, rest], limits).map(Some)
    }

    /// `x**6` with `x**2` replaced, or `x**(2*a + b)` with `x**a`. The symbol `x` counts as `x**1`.
    fn substitute_power(&self, old: &Expr, new: &Expr, limits: &Limits) -> Result<Option<Expr>> {
        let Kind::Power(old_base, old_exponent) = old.kind() else { return Ok(None) };
        let (base, exponent) = match self.kind() {
            Kind::Power(base, exponent) => (base, exponent.clone()),
            Kind::Symbol(_) => (self, Expr::integer(1)),
            _ => return Ok(None),
        };
        if base != old_base {
            return Ok(None);
        }
        let (mut powers, mut rest) = (Vec::new(), Vec::new());
        for part in exponent.terms()? {
            let part = if exponent.is_sum() { part.substitute(old, new, limits)? } else { part };
            match times(&part, old_exponent, base)? {
                Some(times) => powers.push(new.power(&Expr::number(times), limits)?),
                None => rest.push(part),
            }
        }
        if powers.is_empty() {
            return Ok(None);
        }
        powers.push(base.power(&Expr::sum(&rest)?, limits)?);
        Expr::product(&powers, limits).map(Some)
    }
}

/// The number t with `exponent = t*old`, if `(base**old)**t` is the same as `base**exponent`. For a whole
/// number t it always is.
fn times(exponent: &Expr, old: &Expr, base: &Expr) -> Result<Option<Fraction>> {
    let [(own, own_rest), (number, rest)] = [exponent.split_number(), old.split_number()];
    if own_rest != rest || number.is_zero() || own.is_zero() {
        return Ok(None);
    }
    let times = own.divide(&number)?;
    let is_same = times.to_integer().is_some()
        || (base.is_known("positive") && old.is_known("real"))
        || (base.is_known("nonnegative") && old.is_known("nonnegative"));
    Ok(is_same.then_some(times))
}

/// Whether a whole number is a multiple of another one.
fn is_multiple(n: &Integer, divisor: &Integer) -> Result<bool> {
    Ok(n.div_rem(divisor)?.1.is_zero())
}

impl Product {
    /// How many times another product, with a number above zero, goes into this one as a whole.
    fn times_in(&self, old: &Product) -> Result<Option<Integer>> {
        let mut count: Option<Integer> = None;
        for factor in &old.factors {
            let times = self.times_of_power(factor)?;
            let least = count.map_or(times.clone(), |count| count.min(times));
            if least.is_zero() {
                return Ok(None);
            }
            count = Some(least);
        }
        let Some(mut count) = count else { return Ok(None) };
        if old.number != Fraction::ONE {
            count = number_times(&self.number, &old.number, count)?;
        }
        Ok(Some(count).filter(|count| !count.is_zero()))
    }

    /// How many times one power goes into this product.
    fn times_of_power(&self, power: &Expr) -> Result<Integer> {
        let (base, exponent) = power.base_and_exponent()?;
        for own in &self.factors {
            let (own_base, own_exponent) = own.base_and_exponent()?;
            let is_same = own_base == base;
            let times =
                if is_same { whole_times(&own_exponent, &exponent)? } else { Integer::ZERO };
            if !times.is_zero() {
                return Ok(times);
            }
        }
        Ok(Integer::ZERO)
    }
}

/// How many times the power with one exponent goes into the power with another one, as `x**2` goes twice into
/// `x**5`. A fourth root goes into a square root, but a third root doesn't.
fn whole_times(exponent: &Expr, old: &Expr) -> Result<Integer> {
    let [(own, own_rest), (number, rest)] = [exponent.split_number(), old.split_number()];
    if own_rest != rest || own.is_negative() != number.is_negative() {
        return Ok(Integer::ZERO);
    }
    let (own_below, below) = (own.denominator(), number.denominator());
    if !is_multiple(own_below, below)? && !is_multiple(below, own_below)? {
        return Ok(Integer::ZERO);
    }
    Ok(own.divide(&number)?.floor())
}

/// How many times one number can be taken out of another one, but no more than `most` times.
fn number_times(own: &Fraction, old: &Fraction, most: Integer) -> Result<Integer> {
    let (mut rest, mut count) = (own.clone(), Integer::ZERO);
    while count < most
        && is_multiple(rest.numerator(), old.numerator())?
        && is_multiple(rest.denominator(), old.denominator())?
    {
        rest = rest.divide(old)?;
        count += &Integer::ONE;
    }
    Ok(count)
}
