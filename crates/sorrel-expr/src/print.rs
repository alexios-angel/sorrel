//! Expressions as text that Python and SymPy can read.
//!
//! Where brackets are needed, and what goes below a fraction line, follows `StrPrinter` in SymPy's
//! `printing/str.py` (Copyright 2006-2023 SymPy Development Team, BSD licence).

use crate::node::{Constant, Expr, Kind};
use crate::order::Order;
use sorrel_base::Result;
use sorrel_int::Fraction;
use std::fmt;

/// How tightly an expression holds together. Around a weaker one there are brackets.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Strength {
    Sum,
    Product,
    Power,
    Atom,
}

/// How to write fractions that stand alone.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    /// `1/2`, which is easy to read.
    Plain,
    /// `QQ(1, 2)`, because Python takes `1/2` for a rounded number.
    Code,
}

fn strength(e: &Expr) -> Strength {
    match e.kind() {
        Kind::Number(number) if number.is_negative() => Strength::Sum,
        Kind::Number(number) if !number.denominator().is_one() => Strength::Product,
        Kind::Sum(_) => Strength::Sum,
        Kind::Product(product) if product.number.is_negative() => Strength::Sum,
        Kind::Product(_) => Strength::Product,
        Kind::Power(base, _) if is_e(base) => Strength::Atom,
        Kind::Power(..) => Strength::Power,
        Kind::Number(_) | Kind::Constant(_) | Kind::Symbol(_) | Kind::Function(..) => {
            Strength::Atom
        }
    }
}

/// A power of E is printed as the function `exp`, and is never below a fraction line.
fn is_e(base: &Expr) -> bool {
    matches!(base.kind(), Kind::Constant(Constant::E))
}

struct Printer {
    style: Style,
    order: Order,
    text: String,
}

impl Printer {
    fn write(&mut self, e: &Expr) -> Result<()> {
        match e.kind() {
            Kind::Number(number) => self.write_number(number),
            Kind::Constant(constant) => self.text.push_str(match constant {
                Constant::E => "E",
                Constant::I => "I",
                Constant::Pi => "pi",
            }),
            Kind::Symbol(symbol) => self.text.push_str(&symbol.name),
            Kind::Sum(_) => self.write_sum(e)?,
            Kind::Product(_) => self.write_product(e)?,
            Kind::Power(base, exponent) => self.write_power(base, exponent)?,
            Kind::Function(name, arguments) => {
                self.text.push_str(name);
                self.write_list(arguments)?;
            }
        }
        Ok(())
    }

    fn write_number(&mut self, number: &Fraction) {
        let text = match number.to_integer() {
            None if self.style == Style::Code => {
                format!("QQ({}, {})", number.numerator(), number.denominator())
            }
            _ => number.to_string(),
        };
        self.text.push_str(&text);
    }

    fn write_list(&mut self, parts: &[Expr]) -> Result<()> {
        self.text.push('(');
        for (place, part) in parts.iter().enumerate() {
            if place > 0 {
                self.text.push_str(", ");
            }
            self.write(part)?;
        }
        self.text.push(')');
        Ok(())
    }

    /// Writes a part, in brackets if it isn't stronger than this.
    fn write_inside(&mut self, e: &Expr, outside: Strength) -> Result<()> {
        let is_call = self.style == Style::Code && is_fraction(e);
        if strength(e) > outside || is_call {
            return self.write(e);
        }
        self.write_list(std::slice::from_ref(e))
    }

    fn write_sum(&mut self, e: &Expr) -> Result<()> {
        for (place, term) in self.order.terms(e)?.iter().enumerate() {
            let start = self.text.len();
            if term.is_sum() {
                self.write_list(std::slice::from_ref(term))?;
            } else {
                self.write(term)?;
            }
            let is_negative = self.text[start..].starts_with('-');
            match (place, is_negative) {
                (0, _) => {}
                (_, true) => self.text.replace_range(start..=start, " - "),
                (_, false) => self.text.insert_str(start, " + "),
            }
        }
        Ok(())
    }

    fn write_product(&mut self, e: &Expr) -> Result<()> {
        let (number, _) = e.split_number();
        let (mut above, mut below) = (Vec::new(), Vec::new());
        for (part, list) in [(number.numerator(), &mut above), (number.denominator(), &mut below)] {
            if !part.abs().is_one() {
                list.push(Expr::integer(part.abs()));
            }
        }
        for factor in self.order.factors(e)? {
            match factor.split_power() {
                _ if factor.as_number().is_some() => {}
                (base, Some(exponent))
                    if !is_e(base) && exponent.split_number().0.is_negative() =>
                {
                    let positive = exponent.negated()?;
                    below.push(Expr::unchecked_power(base, &positive)?);
                }
                _ => above.push(factor),
            }
        }
        if number.is_negative() {
            self.text.push('-');
        }
        if above.is_empty() {
            above.push(Expr::integer(1));
        }
        self.write_factors(&above)?;
        if !below.is_empty() {
            self.text.push('/');
            let start = self.text.len();
            self.write_factors(&below)?;
            if below.len() > 1 {
                self.text.insert(start, '(');
                self.text.push(')');
            }
        }
        Ok(())
    }

    fn write_factors(&mut self, factors: &[Expr]) -> Result<()> {
        for (place, factor) in factors.iter().enumerate() {
            if place > 0 {
                self.text.push('*');
            }
            self.write_inside(factor, Strength::Product)?;
        }
        Ok(())
    }

    fn write_power(&mut self, base: &Expr, exponent: &Expr) -> Result<()> {
        if is_e(base) {
            self.text.push_str("exp");
            return self.write_list(std::slice::from_ref(exponent));
        }
        let half = |sign: i64| {
            exponent.as_number().is_some_and(|x| *x.numerator() == sign && *x.denominator() == 2)
        };
        if half(1) || half(-1) {
            self.text.push_str(if half(1) { "sqrt" } else { "1/sqrt" });
            return self.write_list(std::slice::from_ref(base));
        }
        if exponent.is_integer_value(-1) {
            self.text.push_str("1/");
            return self.write_inside(base, Strength::Power);
        }
        self.write_inside(base, Strength::Power)?;
        self.text.push_str("**");
        self.write_inside(exponent, Strength::Power)
    }
}

fn is_fraction(e: &Expr) -> bool {
    e.as_number().is_some_and(|number| !number.denominator().is_one())
}

impl Expr {
    /// A power as it is written below a fraction line. Only the exponent 1 is left out.
    fn unchecked_power(base: &Expr, exponent: &Expr) -> Result<Expr> {
        if exponent.is_integer_value(1) {
            return Ok(base.clone());
        }
        Expr::from_kind(Kind::Power(base.clone(), exponent.clone()))
    }

    fn to_text(&self, style: Style) -> Result<String> {
        let mut printer = Printer { style, order: Order::default(), text: String::new() };
        printer.write(self)?;
        Ok(printer.text)
    }

    /// The expression as Python code that gives the same expression, if its symbols are there. A fraction
    /// that stands alone is written as `QQ(1, 2)`, because Python takes `1/2` for a rounded number.
    ///
    /// ```
    /// use sorrel_expr::Expr;
    /// use sorrel_int::Fraction;
    /// let half = Expr::number(Fraction::new(1, 2)?);
    /// assert_eq!(Expr::symbol("x").plus(&half)?.to_code()?, "x + QQ(1, 2)");
    /// assert_eq!(Expr::symbol("x").times(&half)?.to_code()?, "x/2");
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn to_code(&self) -> Result<String> {
        self.to_text(Style::Code)
    }
}

impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Taking an expression apart makes nothing deeper, so this doesn't fail.
        f.write_str(&self.to_text(Style::Plain).map_err(|_| fmt::Error)?)
    }
}

impl fmt::Debug for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
