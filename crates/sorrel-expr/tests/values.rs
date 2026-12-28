//! Whatever a simple form looks like, it has to have the right value. Random expressions are built next to
//! their value at one point, which is a rounded complex number.

use sorrel_base::{Error, Limits, Random, Result};
use sorrel_expr::{Collect, Constant, Expr, Facts, Kind};
use sorrel_int::Fraction;

/// A rounded complex number: real and imaginary part.
#[derive(Clone, Copy, Debug)]
struct Complex(f64, f64);

impl Complex {
    fn plus(self, other: Complex) -> Complex {
        Complex(self.0 + other.0, self.1 + other.1)
    }

    fn times(self, other: Complex) -> Complex {
        Complex(self.0 * other.0 - self.1 * other.1, self.0 * other.1 + self.1 * other.0)
    }

    fn size(self) -> f64 {
        self.0.hypot(self.1)
    }

    /// The logarithm whose imaginary part is above -pi and at most pi. A number next to the negative real
    /// axis is meant to be on it.
    fn logarithm(self) -> Complex {
        let height = if self.1.abs() < 1e-9 * self.0.abs() { 0.0 } else { self.1 };
        Complex(self.size().ln(), height.atan2(self.0))
    }

    fn power(self, exponent: Complex) -> Complex {
        let Complex(size, angle) = self.logarithm().times(exponent);
        Complex(size.exp() * angle.cos(), size.exp() * angle.sin())
    }

    /// Whether two results of rounded arithmetic can be the same number.
    fn is_near(self, other: Complex) -> bool {
        let distance = Complex(self.0 - other.0, self.1 - other.1).size();
        distance <= 1e-6 * (self.size() + other.size() + 1e-3)
    }
}

/// Symbols, what is known about them, and their value.
fn symbols() -> Vec<(Expr, Complex)> {
    let symbol = |name, facts: &[(&str, bool)], real, imaginary| {
        let facts = Facts::new(facts).expect("facts that fit together");
        (Expr::symbol_with(name, facts), Complex(real, imaginary))
    };
    vec![
        symbol("x", &[], 0.7134, 1.3071),
        symbol("y", &[], -1.1093, -0.4217),
        symbol("z", &[], -0.3468, 0.8259),
        symbol("p", &[("positive", true)], 1.7182, 0.0),
        symbol("q", &[("nonnegative", true)], 0.6237, 0.0),
        symbol("r", &[("real", true)], -1.4391, 0.0),
        symbol("s", &[("negative", true)], -0.8516, 0.0),
        symbol("n", &[("integer", true)], -3.0, 0.0),
        symbol("m", &[("even", true)], 2.0, 0.0),
        symbol("o", &[("odd", true)], 5.0, 0.0),
    ]
}

/// The value of an expression with these symbols.
fn value(e: &Expr, symbols: &[(Expr, Complex)]) -> Complex {
    let number = |number: &Fraction| Complex(number.to_f64(), 0.0);
    match e.kind() {
        Kind::Number(x) => number(x),
        Kind::Constant(Constant::E) => Complex(std::f64::consts::E, 0.0),
        Kind::Constant(Constant::Pi) => Complex(std::f64::consts::PI, 0.0),
        Kind::Constant(Constant::I) => Complex(0.0, 1.0),
        Kind::Symbol(_) => {
            symbols.iter().find(|(symbol, _)| symbol == e).expect("a known symbol").1
        }
        Kind::Sum(_) => {
            let terms = e.ordered_terms().expect("the terms of a sum");
            terms.iter().fold(Complex(0.0, 0.0), |sum, term| sum.plus(value(term, symbols)))
        }
        Kind::Product(_) => {
            let factors = e.ordered_factors().expect("the factors of a product");
            factors.iter().fold(Complex(1.0, 0.0), |product, x| product.times(value(x, symbols)))
        }
        Kind::Power(base, exponent) => value(base, symbols).power(value(exponent, symbols)),
        Kind::Function(name, arguments) => match (&**name, &arguments[..]) {
            ("Abs", [x]) => Complex(value(x, symbols).size(), 0.0),
            _ => panic!("no value for {e}"),
        },
    }
}

/// Makes expressions together with their value.
struct Maker {
    random: Random,
    symbols: Vec<(Expr, Complex)>,
}

type Pair = (Expr, Complex);

impl Maker {
    fn new(seed: u64) -> Maker {
        Maker { random: Random::new(seed), symbols: symbols() }
    }

    fn leaf(&mut self) -> Pair {
        let numbers = [1, 2, 3, 4, 5, 6, 8, 9, 12, 16, 18, 27, 36, 50, 72];
        match self.random.below(10) {
            0..6 => {
                let place = self.random.below(self.symbols.len());
                self.symbols[place].clone()
            }
            6 => (Expr::constant(Constant::I), Complex(0.0, 1.0)),
            7 => (Expr::constant(Constant::E), Complex(std::f64::consts::E, 0.0)),
            _ => {
                let number = numbers[self.random.below(numbers.len())];
                (Expr::integer(number), Complex(number as f64, 0.0))
            }
        }
    }

    fn exponent(&mut self) -> Pair {
        let exponents =
            [(2, 1), (3, 1), (-1, 1), (-2, 1), (1, 2), (1, 3), (2, 3), (-1, 2), (5, 2), (-3, 4)];
        if self.random.below(4) == 0 {
            let place = self.random.below(self.symbols.len());
            let (symbol, value) = self.symbols[place].clone();
            let half = Expr::number(Fraction::new(1, 2).expect("a half"));
            let halved = symbol.times(&half).expect("half of a symbol");
            return if self.random.below(2) == 0 {
                (symbol, value)
            } else {
                (halved, value.times(Complex(0.5, 0.0)))
            };
        }
        let (above, below) = exponents[self.random.below(exponents.len())];
        let number = Fraction::new(above, below).expect("a fraction");
        (Expr::number(number), Complex(above as f64 / below as f64, 0.0))
    }

    /// An expression with a few operators. The answer is an error if it divides by zero. A power of zero
    /// has no value to compare, because rounded numbers are only near to it.
    fn pair(&mut self, depth: usize) -> Result<Pair> {
        let limits = Limits::none();
        if depth == 0 {
            return Ok(self.leaf());
        }
        let (a, a_value) = self.pair(depth - 1)?;
        let choice = self.random.below(20);
        if choice >= 13 {
            if a_value.size() < 1e-9 {
                return Err(Error::DivisionByZero);
            }
            let (exponent, value) = self.exponent();
            return Ok((a.power(&exponent, &limits)?, a_value.power(value)));
        }
        let smaller = self.random.below(depth);
        let (b, b_value) = self.pair(smaller)?;
        Ok(match choice {
            0..5 => (a.plus(&b)?, a_value.plus(b_value)),
            5..7 => (a.minus(&b)?, a_value.plus(b_value.times(Complex(-1.0, 0.0)))),
            7..11 => (a.times(&b)?, a_value.times(b_value)),
            _ => (a.over(&b)?, a_value.times(b_value.power(Complex(-1.0, 0.0)))),
        })
    }

    /// Expressions whose value is neither zero nor too large for rounded numbers, so that it means something.
    fn pairs(&mut self, count: usize) -> Vec<Pair> {
        let mut pairs = Vec::new();
        while pairs.len() < count {
            let depth = 1 + self.random.below(4);
            if let Ok((e, value)) = self.pair(depth)
                && (1e-3..1e3).contains(&value.size())
            {
                pairs.push((e, value));
            }
        }
        pairs
    }
}

#[test]
fn simple_forms_have_the_right_value() {
    let mut maker = Maker::new(1);
    for (e, wanted) in maker.pairs(20_000) {
        let found = value(&e, &maker.symbols);
        assert!(found.is_near(wanted), "{e} is {found:?} and not {wanted:?}");
    }
}

#[test]
fn expanded_forms_have_the_right_value() -> Result<()> {
    let mut maker = Maker::new(2);
    let limits = Limits::none();
    for (e, wanted) in maker.pairs(10_000) {
        let expanded = e.expand(&limits)?;
        let found = value(&expanded, &maker.symbols);
        assert!(
            found.is_near(wanted),
            "{e} became {expanded}, which is {found:?} and not {wanted:?}"
        );
    }
    Ok(())
}

#[test]
fn above_and_below_the_line_make_the_whole() -> Result<()> {
    let mut maker = Maker::new(3);
    let limits = Limits::none();
    for (e, wanted) in maker.pairs(10_000) {
        let (above, below) = e.fraction(&limits)?;
        let [above, below] = [above, below].map(|part| value(&part, &maker.symbols));
        let found = above.times(below.power(Complex(-1.0, 0.0)));
        assert!(found.is_near(wanted), "{e} is {found:?} and not {wanted:?}");
    }
    Ok(())
}

#[test]
fn other_forms_have_the_right_value() -> Result<()> {
    let mut maker = Maker::new(7);
    let limits = Limits::none();
    let parts: Vec<Expr> = maker.symbols.iter().map(|(symbol, _)| symbol.clone()).collect();
    for (e, wanted) in maker.pairs(10_000) {
        let forms = [
            ("together", e.together(true, true, &limits)?),
            ("together without a fraction", e.together(false, false, &limits)?),
            ("collect", Collect::default().apply(&e, &parts, &limits)?),
            ("collect with products", Collect::default().with_products(&e, &parts[..2], &limits)?),
        ];
        for (how, form) in forms {
            let found = value(&form, &maker.symbols);
            assert!(found.is_near(wanted), "{e} became {form} by {how}, which is {found:?}");
        }
    }
    Ok(())
}

#[test]
fn what_is_printed_can_be_read_back() -> Result<()> {
    let mut maker = Maker::new(4);
    let limits = Limits::none();
    let plain = |symbols: &[Pair]| -> Vec<Pair> {
        // Reading gives symbols about which nothing is known.
        symbols.iter().map(|(symbol, value)| (Expr::symbol(&symbol.to_string()), *value)).collect()
    };
    for (e, wanted) in maker.pairs(10_000) {
        let back = Expr::read(&e.to_string(), &limits)?;
        let found = value(&back, &plain(&maker.symbols));
        assert!(found.is_near(wanted), "{e} came back as {back}, which is {found:?}");
    }
    Ok(())
}

/// How fast the value of an expression grows with one of the symbols, by two values that are close.
fn slope(e: &Expr, symbols: &[Pair], place: usize) -> Complex {
    let step = 1e-5;
    let beside = |distance: f64| {
        let mut near = symbols.to_vec();
        near[place].1.0 += distance;
        value(e, &near)
    };
    let difference = beside(step).plus(beside(-step).times(Complex(-1.0, 0.0)));
    difference.times(Complex(0.5 / step, 0.0))
}

#[test]
fn derivatives_are_the_slope() {
    let mut maker = Maker::new(5);
    let mut count = 0;
    for (e, _) in maker.pairs(10_000) {
        let place = maker.random.below(3);
        // The derivative of 2**x has a logarithm, and there are none yet.
        let derivative = e.derivative(&maker.symbols[place].0, &Limits::none());
        let Ok(derivative) = derivative else { continue };
        let found = value(&derivative, &maker.symbols);
        let opposite = slope(&e, &maker.symbols, place).times(Complex(-1.0, 0.0));
        if found.size() < 1e3 {
            count += 1;
            let is_near = found.plus(opposite).size() < 1e-3 * (1.0 + found.size());
            assert!(is_near, "({e})' is not {derivative}");
        }
    }
    assert!(count > 7_000, "only {count} derivatives were compared");
}

#[test]
fn replacing_a_symbol_is_the_same_as_another_value() {
    let mut maker = Maker::new(6);
    let pairs = maker.pairs(4_000);
    for ((e, _), new) in pairs.iter().zip(maker.pairs(4_000)) {
        // Only for a symbol about which nothing is known, any value is right.
        let place = maker.random.below(3);
        let mut changed = maker.symbols.clone();
        changed[place].1 = new.1;
        let wanted = value(e, &changed);
        let result = e.substitute(&maker.symbols[place].0, &new.0, &Limits::none());
        let Ok(result) = result else { continue };
        if (1e-3..1e3).contains(&wanted.size()) {
            let found = value(&result, &maker.symbols);
            assert!(
                found.is_near(wanted),
                "{e} became {result}, which is {found:?} and not {wanted:?}"
            );
        }
    }
}
