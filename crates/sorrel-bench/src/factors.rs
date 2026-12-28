//! Factoring polynomials in one variable.

use crate::question::Question;
use crate::run::Run;
use sorrel_base::Limits;
use sorrel_factor::{Factorization, factor, roots};
use sorrel_poly::PolyRing;
use sorrel_ring::PrimeField;

const NONE: Limits = Limits::none();

pub fn answer(question: &mut Question, run: &mut Run) -> bool {
    match question.operation.as_str() {
        "modpoly_factor" | "modpoly_roots" => modulo(question, run),
        _ => return false,
    }
    true
}

fn put_words(run: &mut Run, f: &[u64]) {
    run.put_number(f.len() as u64);
    f.iter().for_each(|&c| run.put_number(c));
}

fn modulo(question: &mut Question, run: &mut Run) {
    let p = question.words(0)[0];
    let ring = PolyRing::new(PrimeField::new(p).unwrap(), "x");
    let f = question.words(1);
    if question.operation == "modpoly_roots" {
        let mut found = Vec::new();
        run.time(|| found = roots(&ring, &f, &NONE).unwrap());
        // The judge asks for the roots without their multiplicities, as factors x - r.
        for (root, _) in found {
            put_words(run, &[(p - root) % p, 1]);
            run.end_part(1);
        }
        return;
    }
    let mut factors = Factorization { unit: 0, factors: Vec::new() };
    run.time(|| factors = factor(&ring, &f, &NONE).unwrap());
    for (g, exponent) in &factors.factors {
        put_words(run, g);
        run.end_part(*exponent as u64);
    }
}
