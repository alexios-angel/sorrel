//! Integers, fractions, and integers modulo n.

use crate::question::Question;
use crate::run::Run;
use sorrel_base::Limits;
use sorrel_int::{Fraction, Integer};
use sorrel_ring::{LongResiduesModN, Ring};
use sorrel_word::Modulus;
use std::hint::black_box;

pub fn answer(question: &mut Question, run: &mut Run) -> bool {
    match question.operation.as_str() {
        "ints_add" | "ints_mul" | "ints_dot" => lists(question, run),
        "int_mul" | "int_div" | "int_gcd" | "int_gcdext" | "int_powmod" => pairs(question, run),
        "int_to_decimal" | "int_from_decimal" => decimal(question, run),
        "fraction_harmonic" | "fractions_dot" | "fraction_mul" => fractions(question, run),
        "mod_dot" | "mod_inverses" | "mod_powers" => residues(question, run),
        "bigmod_dot" => long_residues(question, run),
        _ => return false,
    }
    true
}

fn lists(question: &mut Question, run: &mut Run) {
    let (a, b) = (question.integers(0), question.integers(1));
    let mut c = vec![Integer::ZERO; a.len()];
    let each = |c: &mut [Integer], work: fn(&mut Integer, &Integer, &Integer)| {
        for ((c, a), b) in c.iter_mut().zip(&a).zip(&b) {
            work(c, a, b);
        }
    };
    match question.operation.as_str() {
        "ints_add" => run.time(|| each(&mut c, Integer::assign_sum)),
        "ints_mul" => run.time(|| each(&mut c, Integer::assign_product)),
        _ => {
            c.truncate(1);
            run.time(|| c[0] = Integer::dot(black_box(&a), &b));
        }
    }
    c.iter().for_each(|c| run.put_integer(c));
}

fn pairs(question: &mut Question, run: &mut Run) {
    let none = Limits::none();
    let (a, b) = (question.integer(0), question.integer(1));
    let mut c = Integer::ZERO;
    match question.operation.as_str() {
        "int_mul" => run.time(|| c.assign_product(black_box(&a), &b)),
        "int_gcd" => run.time(|| c = a.gcd(&b)),
        "int_div" => {
            let mut rest = Integer::ZERO;
            run.time(|| (c, rest) = a.div_rem(&b).unwrap());
            run.put_integer(&c);
            return run.put_integer(&rest);
        }
        "int_gcdext" => {
            let (mut s, mut t) = (Integer::ZERO, Integer::ZERO);
            run.time(|| (c, s, t) = a.extended_gcd(&b, &none).unwrap());
            run.put_integer(&c);
            return run.put_number(u64::from(s * &a + t * &b == c));
        }
        _ => {
            let n = question.integer(2);
            run.time(|| c = a.power_mod(&b, &n, &none).unwrap());
        }
    }
    run.put_integer(&c);
}

fn decimal(question: &mut Question, run: &mut Run) {
    let a = question.integer(0);
    let mut text = a.to_string();
    if question.operation == "int_to_decimal" {
        run.time(|| text = a.to_string());
        run.put_text(&text);
    } else {
        let mut b = Integer::ZERO;
        run.time(|| b = text.parse().unwrap());
        run.put_integer(&b);
    }
}

fn fractions(question: &mut Question, run: &mut Run) {
    let mut c = Fraction::ZERO;
    if question.operation == "fraction_harmonic" {
        let count = question.words(0)[0] as i64;
        run.time(|| {
            c = Fraction::ZERO;
            (1..=count).for_each(|k| c += &Fraction::new(1, k).unwrap());
        });
    } else {
        let (a, b) = (question.fractions(0), question.fractions(2));
        run.time(|| c = Fraction::dot(&a, &b));
    }
    run.put_fraction(&c);
}

fn residues(question: &mut Question, run: &mut Run) {
    let n = Modulus::new(question.words(0)[0]).unwrap();
    let (a, b) = (question.words(1), question.words(2));
    let mut c = vec![0; a.len()];
    match question.operation.as_str() {
        "mod_dot" => {
            c.truncate(1);
            run.time(|| c[0] = n.dot(black_box(&a), &b));
        }
        "mod_inverses" => run.time(|| {
            c.iter_mut().zip(&a).for_each(|(c, &a)| *c = n.inverse(a).unwrap());
        }),
        _ => run.time(|| {
            c.iter_mut().zip(&a).zip(&b).for_each(|((c, &a), &b)| *c = n.power(a, b));
        }),
    }
    c.iter().for_each(|&c| run.put_number(c));
}

fn long_residues(question: &mut Question, run: &mut Run) {
    let ring = LongResiduesModN::new(question.integer(0)).unwrap();
    let (a, b) = (question.integers(1), question.integers(2));
    let mut c = Integer::ZERO;
    run.time(|| c = ring.dot(&a, &b));
    run.put_integer(&c);
}
