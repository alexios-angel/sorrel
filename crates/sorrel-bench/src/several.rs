//! Polynomials in several variables.

use crate::question::Question;
use crate::run::Run;
use sorrel_base::Limits;
use sorrel_int::Integer;
use sorrel_mpoly::{MPoly, MPolyRing, Order};
use sorrel_ring::{Integers, ZZ};

const NONE: Limits = Limits::none();

pub fn answer(question: &mut Question, run: &mut Run) -> bool {
    let operations = ["mpoly_mul", "mpoly_divide", "mpoly_gcd", "mpoly_factor"];
    if !operations.contains(&question.operation.as_str()) {
        return false;
    }
    let variables = question.words(0)[0];
    let names = (0..variables).map(|i| format!("x{i}"));
    let ring = MPolyRing::new(ZZ, names, Order::Lex).unwrap();
    let a = polynomial(question, &ring, 1);
    if question.operation == "mpoly_factor" {
        put_factors(run, &ring, &a);
        return true;
    }
    let b = polynomial(question, &ring, 3);
    let mut c = None;
    match question.operation.as_str() {
        "mpoly_mul" => run.time(|| c = Some(ring.multiply(&a, &b, &NONE).unwrap())),
        "mpoly_gcd" => run.time(|| c = Some(ring.gcd(&a, &b, &NONE).unwrap())),
        _ => run.time(|| c = Some(ring.divide_exactly(&a, &b, &NONE).unwrap())),
    }
    put_terms(run, &ring, &c.unwrap());
    true
}

/// The polynomial with the exponents in argument `i` and the coefficients in the next one.
fn polynomial(question: &mut Question, ring: &MPolyRing<Integers>, i: usize) -> MPoly<Integer> {
    let (exponents, coefficients) = (question.words(i), question.integers(i + 1));
    let terms = exponents.chunks_exact(ring.variables().len()).zip(coefficients);
    ring.from_terms(terms).unwrap()
}

/// Each factor is one part, with the hash of its terms and its exponent. The number in front doesn't
/// count.
fn put_factors(run: &mut Run, ring: &MPolyRing<Integers>, f: &MPoly<Integer>) {
    let mut found = None;
    run.time(|| found = Some(ring.factor(f, &NONE).unwrap()));
    for (g, e) in found.unwrap().factors {
        let hash = run.hash_of_parts(|run| put_terms(run, ring, &g));
        run.put_number(hash);
        run.end_part(e as u64);
    }
}

/// The terms may come in any order. The sign of the highest one doesn't count.
fn put_terms(run: &mut Run, ring: &MPolyRing<Integers>, f: &MPoly<Integer>) {
    let is_negative = f.coefficients()[0].is_negative();
    for (exponents, c) in ring.terms(f) {
        run.put_integer(&if is_negative { -c } else { c.clone() });
        exponents.iter().for_each(|&e| run.put_number(e));
        run.end_part(1);
    }
}
