//! Expressions look as they do in SymPy. The answers in these tables were computed with SymPy 1.14.

use sorrel_base::{Limits, Result};
use sorrel_expr::{Collect, Expr};

const FORMS: &[(&str, &str)] = &[
    ("x + x", "2*x"),
    ("x - x", "0"),
    ("2*x + 3*x + y", "5*x + y"),
    ("x*x*x", "x**3"),
    ("x**2*x**(-2)", "1"),
    ("x*y*x", "x**2*y"),
    ("x**a*x**b", "x**a*x**b"),
    ("x**a*x**(2*a)", "x**(3*a)"),
    ("x**a*x", "x*x**a"),
    ("2*(x + 1)", "2*x + 2"),
    ("y*(x + 1)*2", "2*y*(x + 1)"),
    ("-(x - y)", "-x + y"),
    ("1 - x", "1 - x"),
    ("1 - 2*x", "1 - 2*x"),
    ("1 - x*y", "-x*y + 1"),
    ("x**2 - 1", "x**2 - 1"),
    ("-x**2 + x", "-x**2 + x"),
    ("pi - x", "pi - x"),
    ("x*pi + 1", "pi*x + 1"),
    ("sqrt(12)", "2*sqrt(3)"),
    ("sqrt(2)*sqrt(3)", "sqrt(6)"),
    ("sqrt(2)*sqrt(2)", "2"),
    ("sqrt(8) + sqrt(2)", "3*sqrt(2)"),
    ("sqrt(2/3)", "sqrt(6)/3"),
    ("(-8)**(1/3)", "2*(-1)**(1/3)"),
    ("2**(1/2)*6**(1/3)", "2**(5/6)*3**(1/3)"),
    ("4**(1/4)", "sqrt(2)"),
    ("72**(1/3)", "2*3**(2/3)"),
    ("(-1)**(1/3)*(-1)**(2/3)", "-1"),
    ("sqrt(-4)", "2*I"),
    ("I**7", "-I"),
    ("1/I", "-I"),
    ("sqrt(I)", "sqrt(I)"),
    ("sqrt(8*I)", "2*(1 + I)"),
    ("I**(5/2)", "-sqrt(I)"),
    ("(2*x)**3", "8*x**3"),
    ("(x*y)**(-2)", "1/(x**2*y**2)"),
    ("sqrt(4*x)", "2*sqrt(x)"),
    ("sqrt(-4*x)", "2*sqrt(-x)"),
    ("sqrt(x*y)", "sqrt(x*y)"),
    ("sqrt(x*y)*sqrt(x*y)*z", "x*y*z"),
    ("sqrt(x**2)", "sqrt(x**2)"),
    ("sqrt(x)**2", "x"),
    ("(x**(1/3))**(1/2)", "x**(1/6)"),
    ("(x**3)**(1/3)", "(x**3)**(1/3)"),
    ("2**x*3**x", "6**x"),
    ("2**x*2**y", "2**x*2**y"),
    ("2**x*2**(3*x)", "2**(4*x)"),
    ("(1/2)**x", "(1/2)**x"),
    ("y*(1/2)**x", "y/2**x"),
    ("0**x", "0**x"),
    ("0**(a/2)", "0**a"),
    ("1**x", "1"),
    ("x/2", "x/2"),
    ("2*x/3", "2*x/3"),
    ("-x/(3*y)", "-x/(3*y)"),
    ("x**(-2)", "x**(-2)"),
    ("1/sqrt(x)", "1/sqrt(x)"),
    ("2/(x*(x + 1))", "2/(x*(x + 1))"),
    ("(x + y)/(x - y)", "(x + y)/(x - y)"),
    ("1/(3 + 4*I)", "(3 - 4*I)/25"),
    ("(1 + I)**2", "(1 + I)**2"),
    ("(x + y)**2*(x + y)**(-2)", "1"),
    ("f(x)*f(x)", "f(x)**2"),
    ("f(x, y + 1) + 1", "f(x, y + 1) + 1"),
    ("x**(y**z)", "x**(y**z)"),
    ("(x**y)**z", "(x**y)**z"),
    ("x**(1/3)", "x**(1/3)"),
    ("(1/3)**x", "(1/3)**x"),
    ("(-2)**x", "(-2)**x"),
    ("exp(x)*exp(-x)", "1"),
    ("exp(1)", "E"),
    ("exp(2*x)*exp(x)", "exp(3*x)"),
    ("x*y**2 + x**2*y + y**3 + x**3 + x + y + 1", "x**3 + x**2*y + x*y**2 + x + y**3 + y + 1"),
    ("x**(3/2) + x + sqrt(x) + x**2", "x**(3/2) + sqrt(x) + x**2 + x"),
    ("b*a + c*a*b + a", "a*b*c + a*b + a"),
    ("sqrt(2)*x + x + pi*x", "x + sqrt(2)*x + pi*x"),
    ("x**a + x**(2*a) + x", "x + x**(2*a) + x**a"),
    ("3*4*x*0", "0"),
    ("factorial(5) + binomial(6, 2)", "135"),
    ("factorial(n)*factorial(n)", "factorial(n)**2"),
    ("x!", "factorial(x)"),
    ("(x + 1)!", "factorial(x + 1)"),
];

const EXPANDED: &[(&str, &str)] = &[
    ("(x + 1)**3", "x**3 + 3*x**2 + 3*x + 1"),
    ("(x + y)**2*(x - y)", "x**3 + x**2*y - x*y**2 - y**3"),
    ("x*(y + z)*2", "2*x*y + 2*x*z"),
    ("(x + 1)/(x*(x - 1))", "x/(x**2 - x) + 1/(x**2 - x)"),
    ("1/((x + 1)*(x + 2))", "1/(x**2 + 3*x + 2)"),
    ("(x + 1)**(-2)", "1/(x**2 + 2*x + 1)"),
    ("(x + y)**(5/2)", "x**2*sqrt(x + y) + 2*x*y*sqrt(x + y) + y**2*sqrt(x + y)"),
    ("(x*(y + 1))**2", "x**2*y**2 + 2*x**2*y + x**2"),
    ("2**(x + 1)", "2*2**x"),
    ("x**(a + 1)", "x**(a + 1)"),
    ("(2*x)**a", "2**a*x**a"),
    ("(x*y)**a", "(x*y)**a"),
    ("exp(x + y)", "exp(x)*exp(y)"),
    ("(sqrt(2) + 1)**4", "12*sqrt(2) + 17"),
    ("(x + I)**3", "x**3 + 3*I*x**2 - 3*x - I"),
    ("(x + sqrt(2)*y)**2", "x**2 + 2*sqrt(2)*x*y + 2*y**2"),
    ("f((x + 1)**2)", "f(x**2 + 2*x + 1)"),
    ("((x + 1)**2 + y)**2", "x**4 + 4*x**3 + 2*x**2*y + 6*x**2 + 4*x*y + 4*x + y**2 + 2*y + 1"),
    (
        "(x + y + z)**3",
        "x**3 + 3*x**2*y + 3*x**2*z + 3*x*y**2 + 6*x*y*z + 3*x*z**2 + y**3 + 3*y**2*z + 3*y*z**2 + z**3",
    ),
    ("x*(1 - x*(1 - x))", "x**3 - x**2 + x"),
    ("(a + b)*(c + d)*(a - b)", "a**2*c + a**2*d - b**2*c - b**2*d"),
    ("(x + 1)**a*(x + 1)", "x*(x + 1)**a + (x + 1)**a"),
    ("(1 + I)**10", "32*I"),
];

const DERIVATIVES: &[(&str, &str)] = &[
    ("x**5", "5*x**4"),
    ("(x**2 + 1)**3", "6*x*(x**2 + 1)**2"),
    ("x**a", "a*x**a/x"),
    ("sqrt(x)", "1/(2*sqrt(x))"),
    ("1/x", "-1/x**2"),
    ("x/(x + 1)", "-x/(x + 1)**2 + 1/(x + 1)"),
    ("exp(x**2)", "2*x*exp(x**2)"),
    ("y**3", "0"),
    ("x*y*f(y)", "y*f(y)"),
    ("(x + 1)*(x + 2)*(x + 3)", "(x + 1)*(x + 2) + (x + 1)*(x + 3) + (x + 2)*(x + 3)"),
    ("sqrt(x**2 + y)", "x/sqrt(x**2 + y)"),
    ("3*(2*x + 1)**(1/3)", "2/(2*x + 1)**(2/3)"),
];

const FRACTIONS: &[(&str, &str, &str)] = &[
    ("x/y", "x", "y"),
    ("x/3", "x", "3"),
    ("x*y**(-2)/z", "x", "y**2*z"),
    ("x**(-a)", "1", "x**a"),
    ("2/(3*sqrt(x))", "2", "3*sqrt(x)"),
    ("exp(-x)", "1", "exp(x)"),
    ("(x + 1/y)/z", "x + 1/y", "z"),
    ("x + 1/y", "x + 1/y", "1"),
    ("x**(-a - 1)*y", "x**(-a - 1)*y", "1"),
];

const REPLACED: &[(&str, &str, &str, &str)] = &[
    ("x**2 + x", "x", "y + 1", "y + (y + 1)**2 + 1"),
    ("x**4", "x**2", "y", "y**2"),
    ("x**5", "x**2", "y", "x**5"),
    ("x**(2*a)", "x**a", "y", "y**2"),
    ("x**(2*a + b)", "x**a", "y", "x**b*y**2"),
    ("x", "sqrt(x)", "y", "y**2"),
    ("x**(-2)", "x**2", "y", "1/y"),
    ("x*y*z", "x*y", "w", "w*z"),
    ("x**2*y**3", "x*y", "w", "w**2*y"),
    ("x**2*y**3", "x**2*y", "w", "w*y**2"),
    ("x/(y*z)", "y*z", "w", "x/w"),
    ("x + y + z", "x + y", "w", "w + z"),
    ("x - y - z", "y + z", "w", "-w + x"),
    ("6*x", "2*x", "y", "3*y"),
    ("6*x + 1", "2*x", "y", "3*y + 1"),
    ("5*x", "2*x", "y", "5*x"),
    ("-6*x", "-2*x", "y", "3*y"),
    ("6*x", "-2*x", "y", "6*x"),
    ("x/2", "x/2", "y", "y"),
    ("sqrt(x)*y", "x**(1/4)*y", "w", "w*x**(1/4)"),
    ("x + 3", "x + 1", "y", "y + 2"),
    ("f(x) + x", "f(x)", "x", "2*x"),
    ("x + 2", "2", "y", "x + y"),
    ("y - 2", "2", "x", "-x + y"),
    ("2*x**2", "2", "y", "x**y*y"),
    ("x**2*y", "x", "1/y", "1/y"),
];

/// Each with the answer as it is, with `deep`, and without a fraction.
const TOGETHER: &[(&str, &str, &str, &str)] = &[
    ("1/x + 1/y", "(x + y)/(x*y)", "(x + y)/(x*y)", "1/y + 1/x"),
    ("1/(x*y) + 1/y**2", "(x + y)/(x*y**2)", "(x + y)/(x*y**2)", "(1/y + 1/x)/y"),
    (
        "1/(1 + 1/x) + 1/(1 + 1/y)",
        "(x*(y + 1) + y*(x + 1))/((x + 1)*(y + 1))",
        "(x*(y + 1) + y*(x + 1))/((x + 1)*(y + 1))",
        "1/(1 + 1/y) + 1/(1 + 1/x)",
    ),
    ("x/2 + 1", "(x + 2)/2", "(x + 2)/2", "(x + 2)/2"),
    ("x/2 + y/3", "(3*x + 2*y)/6", "(3*x + 2*y)/6", "(3*x + 2*y)/6"),
    ("2*x**2 + 4*x*y", "2*x*(x + 2*y)", "2*x*(x + 2*y)", "2*x*(x + 2*y)"),
    ("exp(-x) + exp(-x)/x", "(x + 1)*exp(-x)/x", "(x + 1)*exp(-x)/x", "(1 + 1/x)*exp(-x)"),
    (
        "exp(-2*x) + exp(-3*x)/x",
        "(x*exp(x) + 1)*exp(-3*x)/x",
        "(x*exp(x) + 1)*exp(-3*x)/x",
        "(1 + exp(-x)/x)*exp(-2*x)",
    ),
    ("sqrt(x) + 1/sqrt(x)", "(x + 1)/sqrt(x)", "(x + 1)/sqrt(x)", "sqrt(x) + 1/sqrt(x)"),
    (
        "x**(3*a)/y + x**(2*a)",
        "x**(2*a)*(x**a + y)/y",
        "x**(2*a)*(x**a + y)/y",
        "x**(2*a)*(x**a/y + 1)",
    ),
    ("(1/x + 1)**2*z", "z*(x + 1)**2/x**2", "z*(x + 1)**2/x**2", "z*(1 + 1/x)**2"),
    ("-x - y", "-x - y", "-x - y", "-x - y"),
    ("-x/2 - 1/y", "(-x*y - 2)/(2*y)", "(-x*y - 2)/(2*y)", "(-x - 2/y)/2"),
    ("f(1/x + 1/y)", "f(1/y + 1/x)", "f((x + y)/(x*y))", "f(1/y + 1/x)"),
    (
        "(6*x + 4)/(x + 1) + 2",
        "2*(4*x + 3)/(x + 1)",
        "2*(4*x + 3)/(x + 1)",
        "2*(1 + (3*x + 2)/(x + 1))",
    ),
    ("1/(2*x + 2) + 1/(3*x + 3)", "5/(6*(x + 1))", "5/(6*(x + 1))", "5/(6*(x + 1))"),
    (
        "(x + 1)**2/y + (x + 1)/z",
        "(x + 1)*(y + z*(x + 1))/(y*z)",
        "(x + 1)*(y + z*(x + 1))/(y*z)",
        "(x + 1)*(1/z + (x + 1)/y)",
    ),
    ("sqrt(2)*x + 1/sqrt(2)", "sqrt(2)*(2*x + 1)/2", "sqrt(2)*(2*x + 1)/2", "sqrt(2)*(2*x + 1)/2"),
    ("2**x + 2**(x + 1)*y", "2**x + 2**(x + 1)*y", "2**x + 2**(x + 1)*y", "2**x + 2**(x + 1)*y"),
    ("1/x**2 + 1/y", "(x**2 + y)/(x**2*y)", "(x**2 + y)/(x**2*y)", "1/y + x**(-2)"),
    ("x**3*y + x*y**2", "x*y*(x**2 + y)", "x*y*(x**2 + y)", "x*y*(x**2 + y)"),
    (
        "x**2/y**3 + x**3/y",
        "x**2*(x*y**2 + 1)/y**3",
        "x**2*(x*y**2 + 1)/y**3",
        "x**2*(x + y**(-2))/y",
    ),
    ("7", "7", "7", "7"),
];

/// What to collect, and whether only the same power counts. `None` leaves that open.
const COLLECTED: &[(&str, &str, &str, &str)] = &[
    ("a*x**2 + b*x**2 + a*x - b*x + c", "x", "False", "c + x**2*(a + b) + x*(a - b)"),
    ("x**2 + y*x**2 + x*y + y + a*y", "x, y", "False", "x**2*(y + 1) + x*y + y*(a + 1)"),
    ("a*x**c + b*x**c", "x", "False", "a*x**c + b*x**c"),
    ("a*x**c + b*x**c", "x**c", "False", "x**c*(a + b)"),
    ("a*x**(2*c) + b*x**(2*c)", "x**c", "False", "x**(2*c)*(a + b)"),
    ("a*exp(2*x) + b*exp(2*x)", "exp(x)", "False", "(a + b)*exp(2*x)"),
    ("a*x**7 + b*x**7", "x", "True", "a*x**7 + b*x**7"),
    ("a*x**7 + b*x**7", "x**7", "True", "x**7*(a + b)"),
    ("x*exp(x) + f(x)*y + f(x)*2 + 3*x", "x", "None", "x*exp(x) + 3*x + (y + 2)*f(x)"),
    ("a*x*y + x*y + b*x + x", "x, y", "None", "x*y*(a + 1) + x*(b + 1)"),
    ("(a*x + b*x)*z + 1/(a*x + b*x)", "x", "False", "x*z*(a + b) + 1/(x*(a + b))"),
    ("a*f(x) + b*f(x)", "f(x)", "False", "(a + b)*f(x)"),
    ("a*x*y + b*x*y + x", "x*y", "False", "x*y*(a + b) + x"),
    ("a*x**2*y**2 + b*x**2*y**2", "x*y", "False", "x**2*y**2*(a + b)"),
    ("a*(2*x)**c + b*x**c", "x**c", "False", "a*(2*x)**c + b*x**c"),
    ("a*sqrt(x) + b*sqrt(x) + x*y + x*z", "sqrt(x)", "False", "sqrt(x)*(a + b) + x*(y + z)"),
    ("a*x + b*x", "-x", "False", "x*(a + b)"),
    ("a*x + 2*x", "y", "False", "a*x + 2*x"),
];

fn read(text: &str) -> Expr {
    Expr::read(text, &Limits::none()).unwrap_or_else(|error| panic!("{text}: {error}"))
}

#[test]
fn simple_forms() {
    for (text, wanted) in FORMS {
        assert_eq!(read(text).to_string(), *wanted, "for {text}");
    }
}

#[test]
fn expanded() -> Result<()> {
    for (text, wanted) in EXPANDED {
        let found = read(text).expand(&Limits::none())?;
        assert_eq!(found.to_string(), *wanted, "for {text}");
    }
    Ok(())
}

#[test]
fn derivatives() -> Result<()> {
    for (text, wanted) in DERIVATIVES {
        let found = read(text).derivative(&Expr::symbol("x"), &Limits::none())?;
        assert_eq!(found.to_string(), *wanted, "for {text}");
    }
    Ok(())
}

#[test]
fn fractions() -> Result<()> {
    for (text, above, below) in FRACTIONS {
        let found = read(text).fraction(&Limits::none())?;
        assert_eq!([found.0, found.1].map(|part| part.to_string()), [*above, *below], "for {text}");
    }
    Ok(())
}

#[test]
fn replaced() -> Result<()> {
    for (text, old, new, wanted) in REPLACED {
        let found = read(text).substitute(&read(old), &read(new), &Limits::none())?;
        assert_eq!(found.to_string(), *wanted, "for {old} = {new} in {text}");
    }
    Ok(())
}

#[test]
fn with_a_common_denominator() -> Result<()> {
    let limits = Limits::none();
    for (text, wanted, wanted_deep, wanted_factors) in TOGETHER {
        assert_eq!(read(text).together(false, true, &limits)?.to_string(), *wanted, "for {text}");
        let found = read(text).together(true, true, &limits)?;
        assert_eq!(found.to_string(), *wanted_deep, "for {text}, also inside");
        let found = read(text).together(false, false, &limits)?;
        assert_eq!(found.to_string(), *wanted_factors, "for {text}, without a fraction");
    }
    Ok(())
}

#[test]
fn collected() -> Result<()> {
    let limits = Limits::none();
    for (text, parts, exact, wanted) in COLLECTED {
        let parts: Vec<Expr> = parts.split(", ").map(read).collect();
        let collect = Collect { exact: *exact == "True", change: None };
        let found = if *exact == "None" {
            collect.with_products(&read(text), &parts, &limits)?
        } else {
            collect.apply(&read(text), &parts, &limits)?
        };
        assert_eq!(found.to_string(), *wanted, "for {text}");
    }
    Ok(())
}
