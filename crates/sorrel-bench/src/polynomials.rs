//! Polynomials in one variable.

use crate::question::Question;
use crate::run::Run;
use sorrel_base::Limits;
use sorrel_int::Integer;
use sorrel_poly::{PolyDivisor, PolyRing};
use sorrel_ring::{EuclideanDomain, PrimeField, QQ, Ring, ZZ};

const NONE: Limits = Limits::none();

pub fn answer(question: &mut Question, run: &mut Run) -> bool {
    match question.operation.as_str() {
        "modpoly_mul" | "modpoly_divrem" | "modpoly_gcd" | "modpoly_values" | "modpoly_powmod" => {
            modulo(question, run);
        }
        "intpoly_mul" | "intpoly_gcd" | "intpoly_resultant" => integers(question, run),
        "ratpoly_mul" => fractions(question, run),
        _ => return false,
    }
    true
}

fn put_words(run: &mut Run, f: &[u64]) {
    run.put_number(f.len() as u64);
    f.iter().for_each(|&c| run.put_number(c));
}

fn put_integers(run: &mut Run, f: &[Integer]) {
    run.put_number(f.len() as u64);
    f.iter().for_each(|c| run.put_integer(c));
}

fn modulo(question: &mut Question, run: &mut Run) {
    let ring = PolyRing::new(PrimeField::new(question.words(0)[0]).unwrap(), "x");
    let (a, b) = (question.words(1), question.words(2));
    let mut c = Vec::new();
    match question.operation.as_str() {
        "modpoly_mul" => run.time(|| c = ring.multiply(&a, &b, &NONE).unwrap()),
        "modpoly_gcd" => run.time(|| c = ring.gcd(&a, &b, &NONE).unwrap()),
        "modpoly_divrem" => {
            let mut rest = Vec::new();
            run.time(|| (c, rest) = ring.div_rem(&a, &b, &NONE).unwrap());
            put_words(run, &c);
            return put_words(run, &rest);
        }
        "modpoly_values" => {
            run.time(|| c = ring.values(&a, &b, &NONE).unwrap());
            return c.iter().for_each(|&c| run.put_number(c));
        }
        _ => {
            let (exponent, f) = (Integer::from(b[0]), question.words(3));
            run.time(|| {
                let divisor = PolyDivisor::new(&ring, &f, 2 * f.len(), &NONE).unwrap();
                c = divisor.power(&ring, &a, &exponent, &NONE).unwrap();
            });
        }
    }
    put_words(run, &c);
}

fn integers(question: &mut Question, run: &mut Run) {
    let ring = PolyRing::new(ZZ, "x");
    let (a, b) = (ring.trim(question.integers(0)), ring.trim(question.integers(1)));
    let mut c = Vec::new();
    match question.operation.as_str() {
        "intpoly_mul" => run.time(|| c = ring.multiply(&a, &b, &NONE).unwrap()),
        "intpoly_gcd" => run.time(|| c = ring.gcd(&a, &b, &NONE).unwrap()),
        _ => {
            let mut resultant = Integer::ZERO;
            run.time(|| resultant = ring.resultant(&a, &b, &NONE).unwrap());
            return run.put_integer(&resultant);
        }
    }
    put_integers(run, &c);
}

fn fractions(question: &mut Question, run: &mut Run) {
    let ring = PolyRing::new(QQ, "x");
    let (a, b) = (question.fractions(0), question.fractions(2));
    let mut c = Vec::new();
    run.time(|| c = ring.mul(&a, &b));
    run.put_number(c.len() as u64);
    c.iter().for_each(|c| run.put_fraction(c));
}
