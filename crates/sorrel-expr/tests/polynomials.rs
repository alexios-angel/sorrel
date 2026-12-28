//! Expressions as polynomials. The table holds what SymPy 1.14 finds, and random expressions are expanded in
//! two ways.

use sorrel_base::{Error, Limits, Random, Result};
use sorrel_expr::{Expr, Polynomials};
use sorrel_int::{Fraction, Integer};

fn read(text: &str) -> Expr {
    Expr::read(text, &Limits::none()).expect("a text that can be read")
}

/// The generators, and the exponents of each term with its coefficient.
const READ: &[(&str, &str, &str)] = &[
    ("x*y + z", "x, y, z", "1 1 0: 1; 0 0 1: 1"),
    (
        "a*x**2 + b*y + c*z + p*q + w",
        "x, y, z, p, q, w, a, b, c",
        "2 0 0 0 0 0 1 0 0: 1; 0 1 0 0 0 0 0 1 0: 1; 0 0 1 0 0 0 0 0 1: 1; 0 0 0 1 1 0 0 0 0: 1; \
         0 0 0 0 0 1 0 0 0: 1",
    ),
    (
        "x10 + x2 + x1 + x + y3",
        "x, x1, x2, x10, y3",
        "1 0 0 0 0: 1; 0 1 0 0 0: 1; 0 0 1 0 0: 1; 0 0 0 1 0: 1; 0 0 0 0 1: 1",
    ),
    ("alpha*x + beta", "x, alpha, beta", "1 1 0: 1; 0 0 1: 1"),
    ("x + 1/x", "x, 1/x", "1 0: 1; 0 1: 1"),
    ("sqrt(x) + x", "x, sqrt(x)", "1 0: 1; 0 1: 1"),
    ("sqrt(x)**3 + 1", "sqrt(x)", "3: 1; 0: 1"),
    ("x**(2*a) + x**(3*a)", "x**a", "3: 1; 2: 1"),
    ("2**x + 2**(2*x) + 4**x", "2**x, 4**x", "2 0: 1; 1 0: 1; 0 1: 1"),
    ("exp(x) + exp(-x)", "exp(-x), exp(x)", "1 0: 1; 0 1: 1"),
    ("exp(2*x/3) + exp(x)", "exp(x), exp(x/3)", "1 0: 1; 0 2: 1"),
    ("pi*x + E*x + sqrt(2)", "x, E, pi, sqrt(2)", "1 1 0 0: 1; 1 0 1 0: 1; 0 0 0 1: 1"),
    ("f(x)**2 + f(y) + f(x + 1)", "f(x + 1), f(x), f(y)", "1 0 0: 1; 0 2 0: 1; 0 0 1: 1"),
    ("(x + y)**2*(x - y)", "x, y", "3 0: 1; 2 1: 1; 1 2: -1; 0 3: -1"),
    ("x/2 + y/3", "x, y", "1 0: 1/2; 0 1: 1/3"),
    ("5", "", ": 5"),
];

/// The same with given generators, whose coefficients are expressions.
const READ_WITH: &[(&str, &str, &str)] = &[
    ("x*y + z", "y", "1: x; 0: z"),
    ("x*y + z + 2", "z, x", "1 0: 1; 0 1: y; 0 0: 2"),
    ("(x + y)**3", "x", "3: 1; 2: 3*y; 1: 3*y**2; 0: y**3"),
    ("x*f(y) + 1", "x", "1: f(y); 0: 1"),
    ("x*sqrt(y) + 1", "x", "1: sqrt(y); 0: 1"),
    ("x*sqrt(y) + 1", "sqrt(y)", "1: x; 0: 1"),
    ("x**2/3 + x*y", "x", "2: 1/3; 1: y"),
];

fn names(generators: &[Expr]) -> String {
    generators.iter().map(Expr::to_string).collect::<Vec<_>>().join(", ")
}

/// Takes `2 1: 3*y` apart.
fn read_term(term: &str) -> (Vec<u64>, Expr) {
    let (exponents, coefficient) = term.split_once(':').expect("exponents and a coefficient");
    let exponents = exponents.split_whitespace().map(|e| e.parse().expect("an exponent"));
    (exponents.collect(), read(coefficient))
}

#[test]
fn read_without_generators() -> Result<()> {
    for (text, generators, terms) in READ {
        let polys = Polynomials::new(&[read(text)], &[], &Limits::none())?;
        assert_eq!(names(polys.generators()), *generators, "for {text}");
        let found: Vec<_> = polys.ring().terms(&polys.polys()[0]).collect();
        let found: Vec<_> = found.into_iter().map(|(e, c)| (e, Expr::number(c.clone()))).collect();
        assert_eq!(found, terms.split("; ").map(read_term).collect::<Vec<_>>(), "for {text}");
    }
    Ok(())
}

/// What stands in front of a product of powers of the first generators.
fn coefficient(polys: &Polynomials, exponents: &[u64]) -> Result<Expr> {
    let count = exponents.len();
    let terms = polys.ring().terms(&polys.polys()[0]).filter(|(e, _)| e[..count] == *exponents);
    let rest = |(mut e, c): (Vec<u64>, &Fraction)| {
        e[..count].fill(0);
        (e, c.clone())
    };
    let coefficient = polys.ring().from_terms(terms.map(rest))?;
    polys.expression(&coefficient, &Limits::none())
}

#[test]
fn read_with_generators() -> Result<()> {
    for (text, given, terms) in READ_WITH {
        let given: Vec<Expr> = given.split(", ").map(read).collect();
        let polys = Polynomials::new(&[read(text)], &given, &Limits::none())?;
        assert_eq!(polys.generators()[..given.len()], given, "for {text}");
        for (exponents, wanted) in terms.split("; ").map(read_term) {
            assert_eq!(coefficient(&polys, &exponents)?, wanted, "{exponents:?} in {text}");
        }
    }
    Ok(())
}

#[test]
fn refused_by_name() {
    let refused = [
        ("I*x + 1", "", "not supported: polynomials with I in their coefficients"),
        ("x**(2**63) + 1", "", "not supported: exponents from 2^63 on"),
        ("x**(2**64) + 1", "", "not supported: exponents from 2^63 on"),
        ("sqrt(x) + x", "x", "sqrt(x) contains an element of the set of generators"),
        ("x*f(y)", "y", "f(y) contains an element of the set of generators"),
        ("sqrt(2)*x", "x", "not supported: polynomials with sqrt(2) in their coefficients"),
        ("x/y", "x", "not supported: polynomials with 1/y in their coefficients"),
        ("x*y + sqrt(y)", "x", "not supported: polynomials with sqrt(y) and its symbols"),
        ("x + 1", "x, x", "a generator is given twice"),
    ];
    for (text, given, why) in refused {
        let given: Vec<Expr> = given.split(", ").filter(|g| !g.is_empty()).map(read).collect();
        let error = Polynomials::new(&[read(text)], &given, &Limits::none());
        let error = error.expect_err("a refusal").to_string();
        assert!(error.starts_with(why), "{text} by {} gave: {error}", names(&given));
    }
}

/// Makes expressions out of sums, products and whole powers of three symbols.
struct Maker(Random);

impl Maker {
    fn number(&mut self) -> Expr {
        let above = self.0.below(19) as i64 - 9;
        let below = [1, 1, 1, 2, 3, 10][self.0.below(6)];
        Expr::number(Fraction::new(above, below).expect("a fraction"))
    }

    fn make(&mut self, depth: usize) -> Result<Expr> {
        if depth == 0 {
            return Ok(match self.0.below(5) {
                0 => self.number(),
                i => Expr::symbol(["x", "y", "z", "x"][i - 1]),
            });
        }
        let a = self.make(depth - 1)?;
        let smaller = self.0.below(depth);
        match self.0.below(8) {
            0..3 => a.plus(&self.make(smaller)?),
            3 => a.minus(&self.make(smaller)?),
            4..6 => a.times(&self.make(smaller)?),
            6 => a.times(&self.number()),
            _ => a.power(&Expr::integer(self.0.below(4) as i64), &Limits::none()),
        }
    }
}

#[test]
fn both_ways_to_expand_agree() -> Result<()> {
    let limits = Limits::none();
    let mut maker = Maker(Random::new(1));
    // With a function in it, nothing is a polynomial in symbols any more, and the general way is taken.
    let other = read("f(w)");
    for _ in 0..3_000 {
        let e = maker.make(5)?;
        let fast = e.expand(&limits)?;
        let slow = e.plus(&other)?.expand(&limits)?.minus(&other)?;
        assert_eq!(fast, slow, "for {e}");
        assert_eq!(fast.to_string(), slow.to_string(), "for {e}");
        assert_eq!(fast.expand(&limits)?, fast, "expanded twice: {e}");
    }
    Ok(())
}

#[test]
fn there_and_back() -> Result<()> {
    let limits = Limits::none();
    let mut maker = Maker(Random::new(2));
    let parts = ["x", "f(x)", "1/y", "sqrt(z)", "pi", "2**x"].map(read);
    for i in 0..2_000 {
        let e = maker.make(4)?.substitute(&read("y"), &parts[i % parts.len()], &limits)?;
        let polys = Polynomials::new(std::slice::from_ref(&e), &[], &limits)?;
        let back = polys.expression(&polys.polys()[0], &limits)?;
        assert_eq!(back, e.expand(&limits)?, "for {e}");
    }
    Ok(())
}

#[test]
fn several_share_their_generators() -> Result<()> {
    let limits = Limits::none();
    let polys = Polynomials::new(&[read("x + 1"), read("y"), read("0")], &[], &limits)?;
    assert_eq!(names(polys.generators()), "x, y");
    let degrees: Vec<_> = polys.polys().iter().map(|f| polys.ring().degrees(f)).collect();
    assert_eq!(degrees, [Some(vec![1, 0]), Some(vec![0, 1]), None]);
    Ok(())
}

#[test]
fn two_symbols_may_share_a_name() -> Result<()> {
    let limits = Limits::none();
    let facts = sorrel_expr::Facts::new(&[("positive", true)])?;
    let (x, positive) = (Expr::symbol("x"), Expr::symbol_with("x", facts));
    let product = x.plus(&positive)?.times(&x.minus(&positive)?)?;
    let square = Expr::integer(2);
    let wanted = x.power(&square, &limits)?.minus(&positive.power(&square, &limits)?)?;
    assert_eq!(product.expand(&limits)?, wanted);
    Ok(())
}

#[test]
fn large_exponents() -> Result<()> {
    let limits = Limits::none();
    assert_eq!(
        read("x**(2**40)*(x**(2**40) + 1)").expand(&limits)?,
        read("x**(2**41) + x**(2**40)")
    );
    // Beyond the exponents of polynomials, the general way still works.
    let f = read("x**(2**62)*(x**(2**62) + 1)*(x**(2**63) + 1)").expand(&limits)?;
    assert_eq!(f, read("x**(2**64) + x**(2**63 + 2**62) + x**(2**63) + x**(2**62)"));
    let huge = Integer::from(2).power_within(70, &limits)?;
    let power = Expr::symbol("x").power(&Expr::integer(huge), &limits)?;
    assert_eq!(power.expand(&limits)?, power);
    Ok(())
}

#[test]
fn expanding_can_be_stopped() -> Result<()> {
    let f = read("(a + b + c + d + e + x + y + z)**40");
    let result = f.expand(&Limits::none().with_seconds(0.05)?);
    assert!(matches!(result, Err(Error::Stopped(_))), "it was not stopped by the time");
    let result = f.expand(&Limits::none().with_bytes(1 << 20));
    assert!(matches!(result, Err(Error::Stopped(_))), "it was not stopped by the memory");
    Ok(())
}
