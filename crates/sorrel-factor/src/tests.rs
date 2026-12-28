//! Tests of the bounds that the factors over the integers rest on.

use crate::cyclotomic::cyclotomic;
use crate::integers::coefficient_bound;
use crate::knapsack::cld_bound;
use sorrel_base::{Limits, Random};
use sorrel_int::Integer;
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{Integers, Ring, ZZ};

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

/// A random polynomial with coefficients of so many bits, and no zero at either end.
fn random_poly(random: &mut Random, degree: usize, bits: u32) -> Poly<Integers> {
    let mut each = |_| Integer::from(random.below(1 << bits) as i64 - (1 << (bits - 1)));
    let mut f: Vec<Integer> = (0..=degree).map(&mut each).collect();
    for end in [0, degree] {
        if f[end].is_zero() {
            f[end] = Integer::ONE;
        }
    }
    f
}

/// Checks the bounds of the coefficients of (f / h) h'.
fn check_logarithmic_derivative(f: &[Integer], h: &[Integer]) {
    let rest = ring().divide_exactly(f, h, &NONE).unwrap();
    let d = multiply(&rest, &ring().derivative(h));
    for (n, c) in d.iter().enumerate() {
        let bound = cld_bound(f, n).unwrap();
        assert!(c.abs() <= bound, "coefficient {n} for {f:?} and {h:?}");
    }
}

#[test]
fn logarithmic_derivatives_are_bounded() {
    let mut random = Random::new(3);
    for round in 0..60 {
        let bits = 1 + (round % 20) as u32;
        let parts: Vec<_> =
            (0..3).map(|i| random_poly(&mut random, 1 + (round + i) % 5, bits)).collect();
        let pair = multiply(&parts[1], &parts[2]);
        let f = multiply(&parts[0], &pair);
        for h in [&parts[0], &parts[1], &pair, &f] {
            check_logarithmic_derivative(&f, h);
        }
    }
}

#[test]
fn logarithmic_derivatives_with_large_and_small_roots() {
    let big = Integer::from(2).power(100);
    let large =
        ring().sub(&ring().from_integers([0, 0, 0, 0, 0, 1]), &ring().constant(big.clone()));
    let small = ring().from_integers([-1, 3]);
    let tiny = ring().add(&ring().scaled(&ring().from_integers([0, 0, 0, 1]), &big), &small);
    for (g, h) in [(&large, &small), (&tiny, &small), (&large, &tiny)] {
        let f = multiply(g, h);
        check_logarithmic_derivative(&f, g);
        check_logarithmic_derivative(&f, h);
    }
}
