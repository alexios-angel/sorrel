//! Tests of the bounds that the factors over the integers rest on.

use crate::cyclotomic::cyclotomic;
use crate::integers::coefficient_bound;
use sorrel_base::Limits;
use sorrel_int::Integer;
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{Integers, ZZ};

const NONE: Limits = Limits::none();

fn ring() -> PolyRing<Integers> {
    PolyRing::new(ZZ, "x")
}

fn multiply(f: &[Integer], g: &[Integer]) -> Poly<Integers> {
    ring().multiply(f, g, &NONE).unwrap()
}

/// The factors of x^105 - 1 have much larger coefficients than x^105 - 1 itself.
#[test]
fn coefficients_of_factors_are_bounded() {
    let parts = [1, 3, 5, 7, 15, 21, 35, 105].map(|n| cyclotomic(n, &NONE).unwrap());
    let f = parts.iter().fold(ring().from_integers([1]), |f, g| multiply(&f, g));
    let bound = coefficient_bound(&f, &NONE).unwrap();
    let mut largest = Integer::ZERO;
    for chosen in 1..(1 << parts.len()) - 1 {
        let each = parts.iter().enumerate().filter(|(i, _)| (chosen >> i) % 2 == 1);
        let g = each.fold(ring().from_integers([1]), |g, (_, part)| multiply(&g, part));
        largest = g.iter().map(Integer::abs).fold(largest, Integer::max);
    }
    assert!(largest > Integer::from(2) && largest <= bound, "{largest}");
}
