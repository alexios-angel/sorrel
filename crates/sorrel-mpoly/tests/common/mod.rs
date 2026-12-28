//! What several test files need: random polynomials, and a look at their form.
#![allow(dead_code)] // No file needs everything.

use sorrel_base::{Limits, Random};
use sorrel_int::Integer;
use sorrel_mpoly::{MPoly, MPolyRing, Order};
use sorrel_ring::Ring;
use std::cmp::{Ordering, Reverse};
use std::collections::BTreeMap;

pub const NONE: Limits = Limits::none();
pub const ORDERS: [Order; 3] = [Order::Lex, Order::Grlex, Order::Grevlex];

/// A polynomial as a table of its terms.
pub type Table<E> = BTreeMap<Vec<u64>, E>;

/// Names for so many variables.
pub fn names(count: usize) -> Vec<String> {
    (0..count).map(|i| format!("x{i}")).collect()
}

/// An integer with one digit, or sometimes a longer one.
pub fn integer(random: &mut Random, digits: usize) -> Integer {
    let mut digits = random.digits(1 + random.clone().below(digits), 0);
    let last = digits.len() - 1;
    digits[last] >>= 1 + random.below(63);
    Integer::from_digits(random.below(2) == 0, &digits)
}

/// A polynomial with random exponents up to these.
pub fn random_poly<R: Ring>(
    ring: &MPolyRing<R>,
    random: &mut Random,
    count: usize,
    largest: &[usize],
    digits: usize,
) -> MPoly<R::Element> {
    let term = |_| {
        let exponents: Vec<_> = largest.iter().map(|&n| random.below(n + 1) as u64).collect();
        (exponents, ring.base().integer(&integer(random, digits)))
    };
    ring.from_terms((0..count).map(term).collect::<Vec<_>>()).unwrap()
}

pub fn table<R: Ring>(ring: &MPolyRing<R>, f: &MPoly<R::Element>) -> Table<R::Element> {
    ring.terms(f).map(|(exponents, c)| (exponents, c.clone())).collect()
}

/// The definition of the orders, as it is in the books.
pub fn compare(order: Order, a: &[u64], b: &[u64]) -> Ordering {
    let degree = |exponents: &[u64]| exponents.iter().sum::<u64>();
    match order {
        Order::Lex => a.cmp(b),
        Order::Grlex => degree(a).cmp(&degree(b)).then(a.cmp(b)),
        Order::Grevlex => {
            let backwards = |x: &[u64]| x.iter().rev().map(|&e| Reverse(e)).collect::<Vec<_>>();
            degree(a).cmp(&degree(b)).then(backwards(a).cmp(&backwards(b)))
        }
    }
}

/// Whether the terms are sorted, none is zero, and making the polynomial again gives the same one.
pub fn check_form<R: Ring>(ring: &MPolyRing<R>, f: &MPoly<R::Element>) {
    let terms: Vec<_> = ring.terms(f).collect();
    assert!(terms.is_sorted_by(|a, b| compare(ring.order(), &a.0, &b.0).is_gt()));
    assert!(terms.iter().all(|(_, c)| !ring.base().is_zero(c)));
    let again = ring.from_terms(terms.into_iter().map(|(e, c)| (e, c.clone())));
    assert!(again.unwrap() == *f, "not the narrowest packing");
}
