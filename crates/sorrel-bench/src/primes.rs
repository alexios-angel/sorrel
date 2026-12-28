//! Primes: tests, the next prime, the primes below a bound, and factors.

use crate::question::Question;
use crate::run::Run;
use sorrel_base::Limits;
use sorrel_int::Integer;
use sorrel_prime::{Primes, factor, factor_word, next_probable_prime};
use sorrel_word::is_prime;
use std::hint::black_box;

pub fn answer(question: &mut Question, run: &mut Run) -> bool {
    match question.operation.as_str() {
        "primes_test" => tests(question, run),
        "next_probable_prime" => next(question, run),
        "primes_below" => below(question, run),
        "factor_words" => factor_words(question, run),
        "int_factor" => factor_integer(question, run),
        _ => return false,
    }
    true
}

fn tests(question: &mut Question, run: &mut Run) {
    let a = question.words(0);
    let mut b = vec![false; a.len()];
    run.time(|| b.iter_mut().zip(black_box(&a)).for_each(|(b, &a)| *b = is_prime(a)));
    b.iter().for_each(|&b| run.put_number(u64::from(b)));
}

fn next(question: &mut Question, run: &mut Run) {
    let a = question.integer(0);
    let mut p = Integer::ZERO;
    run.time(|| p = next_probable_prime(black_box(&a), &Limits::none()).unwrap());
    run.put_integer(&p);
}

fn below(question: &mut Question, run: &mut Run) {
    let limit = question.words(0)[0];
    let (mut count, mut sum) = (0u64, 0u64);
    run.time(|| {
        let primes = Primes::new(0, black_box(limit), &Limits::none()).map(Result::unwrap);
        (count, sum) = primes.fold((0, 0u64), |(count, sum), p| (count + 1, sum.wrapping_add(p)));
    });
    run.put_number(count);
    run.put_number(sum);
}

fn factor_words(question: &mut Question, run: &mut Run) {
    let a = question.words(0);
    let mut factors = Vec::new();
    run.time(|| factors = black_box(&a).iter().map(|&n| factor_word(n).unwrap()).collect());
    for (p, e) in factors.iter().flatten() {
        run.put_number(*p);
        run.end_part(u64::from(*e));
    }
}

fn factor_integer(question: &mut Question, run: &mut Run) {
    let a = question.integer(0);
    let mut factors = Vec::new();
    run.time(|| factors = factor(black_box(&a), &Limits::none()).unwrap());
    for (prime, exponent) in &factors {
        run.put_integer(prime);
        run.end_part(*exponent);
    }
}
