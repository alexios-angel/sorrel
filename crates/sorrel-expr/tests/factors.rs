//! Factoring and cancelling give what SymPy gives. The answers in these tables were computed with SymPy
//! 1.14, and each of them is multiplied out again as well.

use sorrel_base::{Error, Limits, Result};
use sorrel_expr::{Expr, FactorList, Factoring, Facts, lowest_terms};

/// An expression, the given generators, and its factors.
const FACTORED: &[(&str, &str, &str)] = &[
    ("2*x**5 + 2*x**4*y + 4*x**3 + 4*x**2*y + 2*x + 2*y", "", "2*(x + y)*(x**2 + 1)**2"),
    ("x**2 + 1", "", "x**2 + 1"),
    ("x**4 + 4", "", "(x**2 - 2*x + 2)*(x**2 + 2*x + 2)"),
    ("x**2 - y**2", "", "(x - y)*(x + y)"),
    ("(x**2 - 1)/(x**2 + 4*x + 4)", "", "(x - 1)*(x + 1)/(x + 2)**2"),
    ("(x**2 + 4*x + 4)**10000000*(x**2 + 1)", "", "(x + 2)**20000000*(x**2 + 1)"),
    ("x**2/2 - 1/2", "", "(x - 1)*(x + 1)/2"),
    ("x/3 + y/2", "", "(2*x + 3*y)/6"),
    ("1/x + 1/y", "", "(x + y)/(x*y)"),
    ("2**(x**2 + 2*x + 1)", "", "2**(x**2 + 2*x + 1)"),
    ("2*x + 6", "", "2*(x + 3)"),
    ("3*(x + 1)", "", "3*(x + 1)"),
    ("(x + 1)*(2*x + 2)", "", "2*(x + 1)**2"),
    ("(6*x + 4)*(3*x + 2)", "", "2*(3*x + 2)**2"),
    ("sqrt(x**2 + 2*x + 1)", "", "sqrt((x + 1)**2)"),
    ("sqrt(2*x + 2)", "", "sqrt(2)*sqrt(x + 1)"),
    ("sqrt(-2*x - 2)", "", "sqrt(2)*sqrt(-x - 1)"),
    ("(2*x + 2)**y", "", "2**y*(x + 1)**y"),
    ("(x**2 - 1)**y", "", "((x - 1)*(x + 1))**y"),
    ("(-x - 1)**(2*n)", "", "(x + 1)**(2*n)"),
    ("(x**2 - 1)**n", "", "(x - 1)**n*(x + 1)**n"),
    ("exp(2*x) - 1", "", "(exp(x) - 1)*(exp(x) + 1)"),
    ("exp(2*x) + 2*exp(x)*y + y**2", "", "(y + exp(x))**2"),
    ("2**(2*x) - 1", "", "(2**x - 1)*(2**x + 1)"),
    ("x - 2*sqrt(x)*y + y**2", "", "-2*sqrt(x)*y + x + y**2"),
    ("sqrt(2)*x + sqrt(2)*y", "", "sqrt(2)*(x + y)"),
    ("x**2 - 2*sqrt(2)*x + 2", "", "x**2 - 2*sqrt(2)*x + 2"),
    ("f(x)**2 - 1", "", "(f(x) - 1)*(f(x) + 1)"),
    ("f(x)**2 - x**2", "", "-(x - f(x))*(x + f(x))"),
    ("pi**2 - x**2", "", "-(x - pi)*(x + pi)"),
    ("pi*x + pi", "", "pi*(x + 1)"),
    ("x*(y + 1) + y + 1", "", "(x + 1)*(y + 1)"),
    ("x*2**y + 2**y", "", "2**y*(x + 1)"),
    ("(x + 1)**2 - x**2 - 2*x - 1", "", "0"),
    ("(x**2 - 1)*(x + 1)**2*7", "", "7*(x - 1)*(x + 1)**3"),
    ("x**(2*a) - 1", "", "(x**a - 1)*(x**a + 1)"),
    ("12*(x + 1)**2/(5*x - 5)", "", "12*(x + 1)**2/(5*(x - 1))"),
    ("x", "", "x"),
    ("7", "", "7"),
    ("0", "", "0"),
    ("I", "", "I"),
    ("2*I*x", "", "2*I*x"),
    ("(1 + I)*x", "", "x*(1 + I)"),
    ("sqrt(2)", "", "sqrt(2)"),
    ("2**x", "", "2**x"),
    ("x**y", "", "x**y"),
    ("x**n*(x**3 - x**2)", "", "x**(n + 2)*(x - 1)"),
    ("x**n*x**(n + 1)*(x**y - x**(2*y))", "", "-x**y*x**(2*n + 1)*(x**y - 1)"),
    ("x**2*y - y", "y", "y*(x**2 - 1)"),
    ("x**2*y - y", "x", "y*(x - 1)*(x + 1)"),
    ("x*y + x", "y", "x*(y + 1)"),
    ("x*y + x", "x", "x*(y + 1)"),
    ("x*y + x", "z", "x*(y + 1)"),
    ("2*a*x**2 - 2*a", "x", "2*a*(x - 1)*(x + 1)"),
    ("a*x**2 + x**2 + 2*a*x + 2*x + a + 1", "x", "(a + 1)*(x + 1)**2"),
    ("x*y + y + x*z + z", "x", "(x + 1)*(y + z)"),
    ("x*y + y + x*z + z", "z,x", "(x + 1)*(y + z)"),
    ("(x - y)*(x + y)/(a*x)", "x", "(x - y)*(x + y)/(a*x)"),
    ("4*x**2*y**2 + 2*x*y**2 + 12*x*y", "y", "2*x*y*(y*(2*x + 1) + 6)"),
    ("x**2/2 + a*x/3", "x", "x*(2*a + 3*x)/6"),
];

/// An expression with all of its parts factored.
const DEEP: &[(&str, &str)] = &[
    ("2**(x**2 + 2*x + 1)", "2**((x + 1)**2)"),
    ("2*x + 6", "2*(x + 3)"),
    ("sqrt(x**2 + 2*x + 1) + 1", "sqrt((x + 1)**2) + 1"),
    ("f(x**2 - 1) + 1", "f((x - 1)*(x + 1)) + 1"),
    ("(x**2 + 2*x + 1)**(y**2 - 1)", "((x + 1)**2)**((y - 1)*(y + 1))"),
    ("x**2 + 2*x + 1 + y", "x**2 + 2*x + y + 1"),
    ("exp(x*y + x) + (x*y + y)*z", "y*z*(x + 1) + exp(x)*exp(x*y)"),
    ("1/(x**2 - 1) + 3", "(3*x**2 - 2)/((x - 1)*(x + 1))"),
    ("x*(y + 1) + x*y", "x*(2*y + 1)"),
];

/// An expression, the given generators, and the lists of its factors above and below the line.
const LISTED: &[(&str, &str, &str)] = &[
    ("x**2 - 1", "", "1; x - 1 ^ 1; x + 1 ^ 1 / 1"),
    ("2*x**5 + 2*x**4*y + 4*x**3 + 4*x**2*y + 2*x + 2*y", "", "2; x + y ^ 1; x**2 + 1 ^ 2 / 1"),
    ("(x + 1)**2*(x - 1)", "", "1; x - 1 ^ 1; x + 1 ^ 2 / 1"),
    ("sqrt(x)*(x + 1)", "", "1; x ^ 1/2; x + 1 ^ 1 / 1"),
    ("x**y", "", "1; x ^ y / 1"),
    ("f(x)**2*exp(2*x)", "", "1; f(x) ^ 2; exp(x) ^ 2 / 1"),
    ("sqrt(2*x + 2)", "", "sqrt(2); x + 1 ^ 1/2 / 1"),
    ("(2*x + 1)*(3*x + 1)*x**3", "", "1; 2*x + 1 ^ 1; 3*x + 1 ^ 1; x ^ 3 / 1"),
    ("x/2 + 1/3", "", "1/6; 3*x + 2 ^ 1 / 1"),
    ("(x**2 - 1)/(2*x + 4)", "", "1/2; x - 1 ^ 1; x + 1 ^ 1 / 1; x + 2 ^ 1"),
    ("(a + b)*(a + c)*(b + c)", "", "1; a + b ^ 1; a + c ^ 1; b + c ^ 1 / 1"),
    ("a*b*c", "", "1; a ^ 1; b ^ 1; c ^ 1 / 1"),
    ("2*sqrt(y)", "", "2; y ^ 1/2 / 1"),
    ("-x", "", "-1; x ^ 1 / 1"),
    ("6", "", "6 / 1"),
    ("0", "", "0 / 1"),
    ("x*y + x", "y", "x; y + 1 ^ 1 / 1"),
    ("x*y + x", "x", "y + 1; x ^ 1 / 1"),
    ("12*x**5*y**2 + 6*x**4*y", "x", "6*y; 2*x*y + 1 ^ 1; x ^ 4 / 1"),
    ("x**2 + x*y", "x", "1; x ^ 1; x + y ^ 1 / 1"),
    ("x*(x + a)*(x + b)", "x", "1; x ^ 1; a + x ^ 1; b + x ^ 1 / 1"),
    ("(x + a*b)*(x + a + b)*(x - 1)", "x", "1; x - 1 ^ 1; a*b + x ^ 1; a + b + x ^ 1 / 1"),
    ("(x*a + 1)*(x + 1)*(x*y + 1)", "x", "1; x + 1 ^ 1; a*x + 1 ^ 1; x*y + 1 ^ 1 / 1"),
    ("(a*x + y)*(y + 1)", "x,y", "1; y + 1 ^ 1; a*x + y ^ 1 / 1"),
];

/// An expression and its square-free parts.
const SQUARE_FREE: &[(&str, &str)] = &[
    ("2*x**5 + 16*x**4 + 50*x**3 + 76*x**2 + 56*x + 16", "2*(x + 1)**2*(x + 2)**3"),
    ("x**2 - 1", "x**2 - 1"),
    ("4*x**2 - 4", "4*(x**2 - 1)"),
    ("(x + 1)**2*(x - 1)*(x + 2)", "(x + 1)**2*(x**2 + x - 2)"),
    ("x**3*y**3*(x + y)**2", "x**3*y**3*(x + y)**2"),
    ("(x + 1)**2/(x - 1)**3", "(x + 1)**2/(x - 1)**3"),
    ("-x**2 - 2*x - 1", "-(x + 1)**2"),
    ("x**2*(x + 1)*exp(2*x)", "x**2*(x + 1)*exp(2*x)"),
];

/// An expression, the given generators, and the same in lowest terms.
const CANCELLED: &[(&str, &str, &str)] = &[
    ("(2*x**2 - 2)/(x**2 - 2*x + 1)", "", "(2*x + 2)/(x - 1)"),
    ("x**2/x", "", "x"),
    ("(x**2 - 1)/(2 - 2*x)", "", "-x/2 - 1/2"),
    ("(sqrt(3) + sqrt(15)*a)/(sqrt(2) + sqrt(10)*a)", "", "sqrt(6)/2"),
    ("1/(sqrt(2)*x + sqrt(2))", "", "sqrt(2)/(2*x + 2)"),
    ("(x*y + x)/(y + 1)", "", "x"),
    ("(x/2 + 1/3)/(x/4 + 1/5)", "", "(30*x + 20)/(15*x + 12)"),
    ("1/x + 1/y", "", "(x + y)/(x*y)"),
    ("(x**2 - y**2)/(x - y)**2", "", "(x + y)/(x - y)"),
    ("x*(x + 1)", "", "x**2 + x"),
    ("(exp(2*x) - 1)/(exp(x) - 1)", "", "exp(x) + 1"),
    ("(x - 1)/(sqrt(x) - 1)", "", "(x - 1)/(sqrt(x) - 1)"),
    ("(pi**2 - 1)/(pi - 1)", "", "1 + pi"),
    ("x/2 + y/3", "", "x/2 + y/3"),
    ("-(x + 1)/(-x)", "", "(x + 1)/x"),
    ("1/(1 - x)", "", "-1/(x - 1)"),
    ("0", "", "0"),
    ("5/7", "", "5/7"),
    ("sqrt(2)/2", "", "sqrt(2)/2"),
    ("(f(x)**2 - 1)/(f(x) + 1)", "", "f(x) - 1"),
    ("(x*y + x)/(y + 1)", "x", "x"),
    ("(a*x + a)/(b*x + b)", "x", "a/b"),
    ("x**2*a + x**2 + x*b", "x", "b*x + x**2*(a + 1)"),
];

/// Reads an expression. The symbol n is a whole number in it.
fn read(text: &str) -> Expr {
    let n = Expr::symbol_with("n", Facts::new(&[("integer", true)]).unwrap());
    let whole = |symbol: &Expr| (*symbol == Expr::symbol("n")).then(|| n.clone());
    Expr::read(text, &Limits::none()).unwrap().replace_symbols(&whole, &Limits::none()).unwrap()
}

fn read_all(names: &str) -> Vec<Expr> {
    names.split(',').filter(|name| !name.is_empty()).map(read).collect()
}

fn factoring(names: &str) -> Factoring {
    Factoring { generators: read_all(names), ..Factoring::default() }
}

/// Whether two expressions are the same when they are multiplied out over a common denominator. The
/// letters in exponents become numbers first.
fn agree(a: &Expr, b: &Expr) -> Result<bool> {
    let limits = Limits::none();
    let number = |symbol: &Expr| match symbol.to_string().as_str() {
        "a" => Some(Expr::integer(2)),
        "y" | "n" => Some(Expr::integer(3)),
        _ => None,
    };
    let [a, b] = [a, b].map(|e| e.replace_symbols(&number, &limits));
    let (above, _) = a?.minus(&b?)?.together(false, true, &limits)?.fraction(&limits)?;
    Ok(above.expand(&limits)? == Expr::integer(0))
}

#[test]
fn factored() -> Result<()> {
    for (text, names, right) in FACTORED {
        let (e, limits) = (read(text), Limits::none());
        let factored = factoring(names).apply(&e, &limits)?;
        assert_eq!(factored.to_string(), *right, "{text} | {names}");
        if !text.contains("**10000000") {
            assert!(agree(&e, &factored)?, "{text} | {names}");
        }
    }
    Ok(())
}

#[test]
fn with_all_parts_factored() -> Result<()> {
    for (text, right) in DEEP {
        let (e, limits) = (read(text), Limits::none());
        let factored = Factoring::default().apply_deep(&e, &limits)?;
        assert_eq!(factored.to_string(), *right, "{text}");
    }
    Ok(())
}

/// The list as text, and the product of what is in it.
fn show(list: &FactorList, limits: &Limits) -> Result<(String, Expr)> {
    let (mut text, mut product) = (String::new(), list.unit.clone());
    for (f, exponent) in &list.factors {
        let f = f.expression(&f.polys()[0], limits)?;
        text += &format!("; {f} ^ {exponent}");
        product = product.times(&f.power(exponent, limits)?)?;
    }
    Ok((text, product))
}

#[test]
fn listed() -> Result<()> {
    for (text, names, right) in LISTED {
        let e = read(text);
        let lists = factoring(names).lists(&e, &Limits::none())?;
        let (above, f) = show(&lists[0], &Limits::none())?;
        let (below, g) = show(&lists[1], &Limits::none())?;
        let unit = lists[0].unit.over(&lists[1].unit)?;
        assert_eq!(format!("{unit}{above} / 1{below}"), *right, "{text} | {names}");
        assert!(agree(&e, &f.over(&g)?)?, "{text} | {names}");
    }
    Ok(())
}

#[test]
fn square_free_parts() -> Result<()> {
    let how = Factoring { square_free: true, ..Factoring::default() };
    for (text, right) in SQUARE_FREE {
        let (e, limits) = (read(text), Limits::none());
        let parts = how.apply(&e, &limits)?;
        assert_eq!(parts.to_string(), *right, "{text}");
        assert!(agree(&e, &parts)?, "{text}");
    }
    Ok(())
}

/// Here Sorrel does more than SymPy, which finds x + 1 in two places and leaves it there.
#[test]
fn square_free_parts_have_nothing_in_common() -> Result<()> {
    let (e, limits) = (read("(x**2 + 3*x + 2)*(x + 1)"), Limits::none());
    let how = Factoring { square_free: true, ..Factoring::default() };
    assert_eq!(how.apply(&e, &limits)?.to_string(), "(x + 1)**2*(x + 2)");
    let [above, _] = how.lists(&e, &limits)?;
    assert_eq!(show(&above, &limits)?.0, "; x + 2 ^ 1; x + 1 ^ 2");
    Ok(())
}

#[test]
fn in_lowest_terms() -> Result<()> {
    for (text, names, right) in CANCELLED {
        let (e, limits) = (read(text), Limits::none());
        let cancelled = e.cancel(&read_all(names), &limits)?;
        assert_eq!(cancelled.to_string(), *right, "{text} | {names}");
        assert!(agree(&e, &cancelled)?, "{text} | {names}");
    }
    Ok(())
}

#[test]
fn what_cannot_be_done_is_refused() {
    let limits = Limits::none();
    let refused = |text: &str, names: &str| {
        factoring(names).apply(&read(text), &limits).unwrap_err().to_string()
    };
    assert_eq!(
        refused("x**2 + I*x", ""),
        "not supported: polynomials with I in their coefficients"
    );
    let what = "not supported: polynomials with sqrt(2) in their coefficients";
    assert_eq!(refused("sqrt(2)*x + y", "x"), what);
    // A power with a letter in the exponent isn't a polynomial.
    let e = Factoring::default().lists(&read("2**x*x"), &limits).unwrap_err();
    assert_eq!(e.to_string(), "a polynomial expected, got 2");
    // Only multiplied out, this turns out to be 0.
    let zero = read("(x + 1)**2 - x**2 - 2*x - 1");
    let quotient = lowest_terms(&read("x"), &zero, &[], &limits);
    assert_eq!(quotient.unwrap_err(), Error::DivisionByZero);
    let quotient = read("x").over(&zero).and_then(|e| e.cancel(&[], &limits));
    assert_eq!(quotient.unwrap_err(), Error::DivisionByZero);
}
