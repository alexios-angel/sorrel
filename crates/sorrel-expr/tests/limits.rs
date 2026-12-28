//! No input may make the library panic or run out of stack, and long work can be stopped.

use sorrel_base::{Error, Limits, Result, Stop};
use sorrel_expr::{Expr, Factoring, Names};
use std::thread;

/// Runs something with one megabyte of stack. That is what a program gets on Windows.
fn with_small_stack(work: impl FnOnce() + Send + 'static) {
    let thread = thread::Builder::new().stack_size(1 << 20).spawn(work).expect("a thread");
    thread.join().expect("an end without a panic");
}

/// `1 + x*(1 + x*(1 + ...))` as deep as it gets.
fn deepest_sum() -> Expr {
    let (one, x) = (Expr::integer(1), Expr::symbol("x"));
    let mut e = x.clone();
    let deeper = |e: &Expr| e.times(&x)?.plus(&one);
    while let Ok(next) = deeper(&e) {
        e = next;
    }
    e
}

/// `f(f(f(...)**2)**2)**2` as deep as it gets.
fn deepest_power() -> Expr {
    let mut e = Expr::symbol("x");
    let deeper = |e: &Expr| {
        let half = Expr::integer(1).over(&Expr::integer(2))?;
        Expr::function("f", vec![e.clone()])?.power(&half, &Limits::none())
    };
    while let Ok(next) = deeper(&e) {
        e = next;
    }
    e
}

#[test]
fn deep_expressions_need_little_stack() {
    with_small_stack(|| {
        let limits = Limits::none();
        let [x, y] = ["x", "y"].map(Expr::symbol);
        for e in [deepest_sum(), deepest_power()] {
            assert!(e.to_string().len() > 500);
            assert!(e.to_code().is_ok_and(|text| text.len() > 500));
            assert_eq!(e.symbols().len(), 1);
            assert!(!e.contains(&y));
            assert!(e.substitute(&x, &y, &limits).is_ok_and(|other| other != e));
            assert!(e.substitute(&x.times(&y).expect("x*y"), &x, &limits).is_ok());
            assert!(e.fraction(&limits).is_ok());
        }
        assert!(deepest_sum().derivative(&x, &limits).is_ok());
        let quick = Limits::none().with_seconds(0.5).expect("a limit");
        // Multiplying 125 brackets out is quick, but this many functions may only be looked at.
        assert!(deepest_sum().expand(&quick).is_ok());
        assert!(deepest_power().expand(&quick).is_ok());
    });
}

/// Reads the same start and end around an `x`, more and more of them.
fn read_deep_text(start: &str, end: &str) {
    for count in [10, 90, 1_000, 100_000] {
        let text = format!("{}x{}", start.repeat(count), end.repeat(count));
        let result = Expr::read(&text, &Limits::none());
        assert!(count > 10 || result.is_ok(), "{text}");
    }
}

#[test]
fn numbers_with_long_exponents_are_not_written_out() {
    let limits = &Limits::none().with_seconds(0.0).expect("a limit");
    let read = |text, decimals_are_exact| {
        Expr::read_with(text, &Names { meaning: &|_| None, decimals_are_exact, limits })
    };
    let why = |text| read(text, false).expect_err("a rounded number").to_string();
    assert_eq!(read("1e30000000", true), Err(Error::Stopped(Stop::Time)));
    assert!(why("1e3000000").ends_with("expressions are exact"));
    assert!(why("1.25e-1").ends_with("expressions are exact. Write QQ(1, 8) instead"));
}

#[test]
fn deep_text_is_refused_or_read() {
    with_small_stack(|| {
        let limits = Limits::none();
        read_deep_text("(", ")");
        read_deep_text("f(", ")");
        read_deep_text("x*(1 + ", ")");
        ["-", "+", "2**"].iter().for_each(|start| read_deep_text(start, ""));
        for text in ["(".repeat(100_000), ")".repeat(100_000), "x + ".repeat(100_000)] {
            assert!(Expr::read(&text, &limits).is_err());
        }
    });
}

#[test]
fn a_long_expansion_can_be_stopped() -> Result<()> {
    let limits = Limits::none().with_seconds(0.2)?;
    // This has 5,245,786 terms, for which most computers have enough memory.
    let f = Expr::read("(a + b + c + d + e + f + g)**36", &Limits::none())?;
    let start = std::time::Instant::now();
    assert_eq!(f.expand(&limits), Err(Error::Stopped(Stop::Time)));
    assert!(start.elapsed().as_secs_f64() < 2.0);
    Ok(())
}

#[test]
fn long_factoring_can_be_stopped() -> Result<()> {
    let read = |text: &str| Expr::read(text, &Limits::none());
    let high_degree = read("(x**1000 + 2*x + 3)*(x**1001 + 3*x + 5)*(x**1002 + 7*x + 11)")?;
    let high_degree = high_degree.expand(&Limits::none())?;
    let many_terms = read("(a + b + c + d + e + f + g)**60 - 1")?;
    let fraction = many_terms.over(&read("a**2 - b**2")?)?;
    let is_stopped = |work: &dyn Fn(&Limits) -> Result<Expr>| -> Result<bool> {
        let start = std::time::Instant::now();
        let result = work(&Limits::none().with_seconds(0.2)?);
        Ok(matches!(result, Err(Error::Stopped(_))) && start.elapsed().as_secs_f64() < 2.0)
    };
    let factoring = Factoring::default();
    assert!(is_stopped(&|limits| factoring.apply(&high_degree, limits))?);
    assert!(is_stopped(&|limits| factoring.apply(&many_terms, limits))?);
    assert!(is_stopped(&|limits| factoring.apply_deep(&many_terms, limits))?);
    assert!(is_stopped(&|limits| fraction.cancel(&[], limits))?);
    Ok(())
}

#[test]
fn text_that_means_nothing_is_an_error() {
    for text in [
        "",
        " ",
        "x +",
        "* x",
        "x y",
        "2 3",
        "(x",
        "x)",
        "f(x",
        "x,",
        "f(,)",
        "x ** ",
        "1..2",
        "$",
        "x = 2",
        "'x'",
        "[x]",
        "0x",
        "1/0",
        "x/0",
        "0**(-1)",
        "x if y",
        "lambda: x",
        "\u{0}",
        "ä + ",
        "9",
        "x.y",
    ] {
        let result = Expr::read(text, &Limits::none());
        assert_eq!(
            result.is_ok(),
            text == "9",
            "{text:?} gave {:?}",
            result.map(|e| e.to_string())
        );
    }
}

#[test]
fn a_decimal_fraction_is_exact_only_when_asked() {
    let limits = Limits::none();
    assert!(matches!(Expr::read("x + 0.5", &limits), Err(Error::Invalid(_))));
    let names = Names { meaning: &|_| None, decimals_are_exact: true, limits: &limits };
    let half = Expr::read_with("x + 0.5", &names).map(|e| e.to_string());
    assert_eq!(half, Ok("x + 1/2".into()));
}
