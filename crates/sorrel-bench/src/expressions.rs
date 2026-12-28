//! Expressions with symbols. The judge is SymEngine, in `benchmarks/judges/symengine.cpp`.

use crate::question::Question;
use crate::run::Run;
use sorrel_base::{Limits, Result};
use sorrel_expr::{Expr, Kind};
use sorrel_int::Integer;
use std::collections::HashMap;

const NONE: Limits = Limits::none();

pub fn answer(question: &mut Question, run: &mut Run) -> bool {
    // Reading an argument takes it out of the question, and the other areas need theirs.
    if !question.operation.starts_with("expr_") {
        return false;
    }
    let given = question.integers(0);
    let result = match question.operation.as_str() {
        "expr_expand_power" => expand_power(&given[0], run),
        "expr_expand_product" => expand_product(&given[0], run),
        "expr_add_terms" => add_terms(&given, run),
        "expr_diff" => differentiate(&given, run),
        "expr_subs" => substitute(&given, &question.words(1), &question.words(2), run),
        "expr_print_read" => print_and_read(&given, run),
        _ => return false,
    };
    put_expression(run, &result.unwrap());
    true
}

/// The number of parts of an expression and its value at one point. Two expressions that agree there are
/// taken as equal.
fn put_expression(run: &mut Run, expression: &Expr) {
    let parts = match expression.kind() {
        Kind::Sum(_) => expression.ordered_terms().unwrap().len(),
        Kind::Product(_) => expression.ordered_factors().unwrap().len(),
        _ => panic!("every answer is a sum or a product"),
    };
    let mut point = HashMap::from(
        [("w", 7), ("x", 2), ("y", 3), ("z", 5)].map(|(name, n)| (symbol(name), Expr::integer(n))),
    );
    point.extend((0..100).map(|i| (symbol(&format!("y{i}")), Expr::integer(i + 2))));
    let value = expression.replace_symbols(&|name| point.get(name).cloned(), &NONE).unwrap();
    run.put_word(parts as u64);
    run.put_text(&value.to_string());
}

fn symbol(name: &str) -> Expr {
    Expr::symbol(name)
}

fn power(base: &str, exponent: usize) -> Result<Expr> {
    symbol(base).power(&Expr::integer(exponent), &NONE)
}

fn product(parts: &[Expr]) -> Result<Expr> {
    Expr::product(parts, &NONE)
}

fn expand_power(exponent: &Integer, run: &mut Run) -> Result<Expr> {
    let sum = Expr::sum(&[Expr::integer(1), symbol("x"), symbol("y"), symbol("z")])?;
    let exponent = Expr::integer(exponent.clone());
    let mut result = Expr::integer(0);
    run.time(|| result = sum.power(&exponent, &NONE).and_then(|f| f.expand(&NONE)).unwrap());
    Ok(result)
}

fn expand_product(exponent: &Integer, run: &mut Run) -> Result<Expr> {
    let sum = Expr::sum(&["w", "x", "y", "z"].map(symbol))?;
    let f = sum.power(&Expr::integer(exponent.clone()), &NONE)?.expand(&NONE)?;
    let both = f.times(&f.plus(&symbol("w"))?)?;
    let mut result = Expr::integer(0);
    run.time(|| result = both.expand(&NONE).unwrap());
    Ok(result)
}

fn add_terms(a: &[Integer], run: &mut Run) -> Result<Expr> {
    let term = |(k, a): (usize, &Integer)| power("x", k + 1)?.times(&Expr::integer(a.clone()));
    let terms = a.iter().enumerate().map(term).collect::<Result<Vec<_>>>()?;
    let mut result = Expr::integer(0);
    run.time(|| {
        result = Expr::integer(0);
        for term in &terms {
            result.add_term(term).unwrap();
        }
    });
    Ok(result)
}

fn differentiate(a: &[Integer], run: &mut Run) -> Result<Expr> {
    let x = symbol("x");
    let sums = a.iter().map(|a| x.plus(&Expr::integer(a.clone()))).collect::<Result<Vec<_>>>()?;
    let product = product(&sums)?;
    let mut result = Expr::integer(0);
    run.time(|| result = product.derivative(&x, &NONE).unwrap());
    Ok(result)
}

fn substitute(a: &[Integer], first: &[u64], second: &[u64], run: &mut Run) -> Result<Expr> {
    let old = |i: u64| format!("x{i}");
    let change: HashMap<Expr, Expr> =
        (0..100).map(|i| (symbol(&old(i)), symbol(&format!("y{i}")))).collect();
    let term = |((a, &i), &j): ((&Integer, &u64), &u64)| {
        product(&[Expr::integer(a.clone()), symbol(&old(i)), power(&old(j), 2)?])
    };
    let terms = a.iter().zip(first).zip(second).map(term).collect::<Result<Vec<_>>>()?;
    let sum = Expr::sum(&terms)?;
    let mut result = Expr::integer(0);
    let change = |name: &Expr| change.get(name).cloned();
    run.time(|| result = sum.replace_symbols(&change, &NONE).unwrap());
    Ok(result)
}

fn print_and_read(a: &[Integer], run: &mut Run) -> Result<Expr> {
    let term = |(k, a): (usize, &Integer)| {
        product(&[Expr::integer(a.clone()), power("x", k % 100)?, power("y", k / 100)?])
    };
    let terms = a.iter().enumerate().map(term).collect::<Result<Vec<_>>>()?;
    let sum = Expr::sum(&terms)?;
    let mut result = Expr::integer(0);
    run.time(|| result = Expr::read(&sum.to_string(), &NONE).unwrap());
    assert!(result == sum, "the text gives another expression");
    Ok(result)
}
