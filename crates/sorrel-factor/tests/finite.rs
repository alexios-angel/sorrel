//! Factoring over finite fields, checked in a second way each time.

use sorrel_base::{Error, Limits, Random};
use sorrel_factor::{Factorization, FiniteField, factor, is_irreducible, roots, square_free};
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_int::Integer;
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{LongPrimeField, PrimeField, Ring};

const NONE: Limits = Limits::none();

/// All polynomials of a degree over GF(p) whose highest coefficient is 1.
fn monic(p: u64, degree: u32) -> impl Iterator<Item = Vec<u64>> {
    (0..p.pow(degree)).map(move |n| (0..degree).map(|i| n / p.pow(i) % p).chain([1]).collect())
}

fn random_poly<F: FiniteField>(ring: &PolyRing<F>, random: &mut Random, count: usize) -> Poly<F> {
    ring.trim((0..count).map(|_| ring.base().random_element(random)).collect())
}

/// Whether the factors are in their fixed order, each polynomial only once.
fn is_ordered<F: FiniteField>(factors: &Factorization<F>) -> bool {
    let key =
        |(f, e): &(Poly<F>, usize)| (f.len(), *e, f.iter().rev().cloned().collect::<Vec<_>>());
    let keys: Vec<_> = factors.factors.iter().map(key).collect();
    let mut polys: Vec<_> = factors.factors.iter().map(|(f, _)| f.clone()).collect();
    polys.sort();
    polys.dedup();
    keys.windows(2).all(|pair| pair[0] < pair[1]) && polys.len() == keys.len()
}

/// Factors, and checks that the factors multiply out to f, that each has no factors with the test of
/// `sorrel_finite`, and that each polynomial comes only once. Then the factorisation is the only one.
fn check<F: FiniteField>(ring: &PolyRing<F>, f: &Poly<F>) -> Factorization<F> {
    let factors = factor(ring, f, &NONE).unwrap();
    let text = ring.text(f);
    assert_eq!(factors.product(ring, &NONE).as_ref(), Ok(f), "{text}");
    assert!(is_ordered(&factors), "{text}");
    for (g, exponent) in &factors.factors {
        assert!(*exponent > 0 && g.last().is_some_and(|top| ring.base().is_one(top)), "{text}");
        assert_eq!(sorrel_finite::is_irreducible(ring, g, &NONE), Ok(true), "{text}");
        assert_eq!(is_irreducible(ring, g, &NONE), Ok(true), "{text}");
    }
    factors
}

#[test]
fn all_small_polynomials() {
    for (p, most) in [(2, 7), (3, 5), (5, 3), (7, 3)] {
        let ring = PolyRing::new(PrimeField::new(p).unwrap(), "x");
        for f in (1..=most).flat_map(|degree| monic(p, degree)) {
            let factors = check(&ring, &ring.scaled(&f, &(p - 1)));
            let is_one = matches!(factors.factors.as_slice(), [(_, 1)]);
            assert_eq!(is_irreducible(&ring, &f, &NONE), Ok(is_one), "{f:?} mod {p}");
        }
    }
}

#[test]
fn zero_constants_and_lines() {
    let ring = PolyRing::new(PrimeField::new(7).unwrap(), "x");
    let zero = factor(&ring, &[], &NONE).unwrap();
    assert_eq!((zero.unit, zero.factors.len()), (0, 0));
    let three = factor(&ring, &[3], &NONE).unwrap();
    assert_eq!((three.unit, three.factors.len()), (3, 0));
    assert_eq!(check(&ring, &vec![1, 3]).factors, [(vec![5, 1], 1)]);
    assert_eq!(check(&ring, &ring.moved_up(&[2], 9)).factors, [(vec![0, 1], 9)]);
    assert_eq!(square_free(&ring, &[], &NONE).map(|f| f.factors.len()), Ok(0));
    assert!(roots(&ring, &[], &NONE).is_err());
    assert_eq!(roots(&ring, &[4], &NONE), Ok(vec![]));
    for f in [vec![], vec![5], vec![0, 0, 1]] {
        assert_eq!(is_irreducible(&ring, &f, &NONE), Ok(false));
    }
}

/// Over a field with q elements, x^(q^k) - x is the product of all polynomials without factors whose
/// degree divides k, with 1 as their highest coefficient.
fn check_all_of_degree<F: FiniteField>(field: F, k: u64, count: usize) {
    let ring = PolyRing::new(field, "x");
    let size = ring.base().size().power(k).to_usize().unwrap();
    let f = ring.sub(&ring.moved_up(&ring.one(), size), &ring.generator());
    let factors = check(&ring, &f);
    assert_eq!(factors.factors.len(), count, "{:?}", ring.base());
    assert!(
        factors.factors.iter().all(|(g, e)| *e == 1 && (k as usize).is_multiple_of(g.len() - 1))
    );
}

#[test]
fn all_factors_of_some_degrees() {
    let none = &NONE;
    check_all_of_degree(PrimeField::new(2).unwrap(), 8, 2 + 1 + 3 + 30);
    check_all_of_degree(PrimeField::new(3).unwrap(), 4, 3 + 3 + 18);
    check_all_of_degree(PrimeField::new(5).unwrap(), 3, 5 + 40);
    check_all_of_degree(PrimeField::new(13).unwrap(), 2, 13 + 78);
    check_all_of_degree(SmallField::new(2, 2, "a", none).unwrap(), 3, 4 + 20);
    check_all_of_degree(SmallField::new(3, 2, "a", none).unwrap(), 2, 9 + 36);
    check_all_of_degree(
        ExtensionField::new(PrimeField::new(2).unwrap(), 3, "a", none).unwrap(),
        2,
        36,
    );
    check_all_of_degree(
        ExtensionField::new(PrimeField::new(3).unwrap(), 2, "a", none).unwrap(),
        2,
        45,
    );
}

/// Products of random polynomials, some of them to powers, also to multiples of p.
fn check_products<F: FiniteField>(field: F, sizes: &[usize]) {
    let ring = PolyRing::new(field, "x");
    let mut random = Random::new(sizes.len() as u64);
    // Powers p of polynomials over large fields would be too long.
    let p = ring.characteristic().to_u64().filter(|&p| p <= 7).unwrap_or(4);
    for round in 0..6 {
        let mut f = ring.one();
        for &size in sizes {
            let mut g = random_poly(&ring, &mut random, size);
            g.resize(size, ring.base().zero());
            g.push(ring.base().one());
            let exponent = [1, 1, 2, 3, p, p + 1][(round + size) % 6];
            f = ring.mul(&f, &ring.power(&g, exponent));
        }
        let factors = check(&ring, &f);
        let parts = square_free(&ring, &f, &NONE).unwrap();
        assert_eq!(parts.product(&ring, &NONE), Ok(f.clone()));
        check_square_free(&ring, &parts);
        check_roots(&ring, &f, &factors);
    }
}

/// The parts of a square-free factorisation have no square factors, nothing in common, and exponents
/// that differ.
fn check_square_free<F: FiniteField>(ring: &PolyRing<F>, parts: &Factorization<F>) {
    for (i, (a, e)) in parts.factors.iter().enumerate() {
        assert_eq!(ring.gcd(a, &ring.derivative(a), &NONE).map(|g| g.len()), Ok(1));
        for (b, k) in &parts.factors[i + 1..] {
            assert!(e != k && ring.gcd(a, b, &NONE).is_ok_and(|g| g.len() == 1));
        }
    }
}

/// The roots are the factors of degree 1.
fn check_roots<F: FiniteField>(ring: &PolyRing<F>, f: &Poly<F>, factors: &Factorization<F>) {
    let lines = factors.factors.iter().filter(|(g, _)| g.len() == 2);
    let mut expected: Vec<_> = lines.map(|(g, e)| (ring.base().negate(&g[0]), *e)).collect();
    expected.sort();
    assert_eq!(roots(ring, f, &NONE), Ok(expected), "{}", ring.text(f));
}

#[test]
fn products_over_prime_fields() {
    for p in [2, 3, 5, 7, 1_073_741_789, (1 << 61) - 1, 18_446_744_073_709_551_557] {
        check_products(PrimeField::new(p).unwrap(), &[1, 2, 3, 3, 6, 20]);
    }
    let big = LongPrimeField::trusting(Integer::from(2).power(127) - Integer::ONE).unwrap();
    check_products(big, &[2, 3, 3, 9]);
    check_products(PrimeField::new(1_073_741_789).unwrap(), &[60, 100, 2, 2]);
}

#[test]
fn products_over_larger_fields() {
    for (p, k) in [(2, 1), (2, 4), (3, 3), (5, 2), (2, 16)] {
        let field = SmallField::new(p, k, "a", &NONE).unwrap();
        check_products(field, &[1, 2, 2, 3, 5]);
    }
    for (p, k) in [(2, 5), (3, 2), (1_000_003, 3)] {
        let field = ExtensionField::new(PrimeField::new(p).unwrap(), k, "a", &NONE).unwrap();
        check_products(field, &[1, 2, 3, 4]);
    }
}

/// Two polynomials of the same large degree without factors, which only the trace can split.
#[test]
fn equal_halves() {
    let field = PrimeField::new(1_073_741_741).unwrap();
    let ring = PolyRing::new(field, "x");
    let mut random = Random::new(5);
    let mut halves = Vec::new();
    while halves.len() < 2 {
        let mut g = random_poly(&ring, &mut random, 40);
        g.push(1);
        if is_irreducible(&ring, &g, &NONE).unwrap() {
            halves.push(g);
        }
    }
    let f = ring.mul(&halves[0], &halves[1]);
    halves.sort_by(|a, b| a.iter().rev().cmp(b.iter().rev()));
    let factors = check(&ring, &f);
    assert_eq!(factors.factors, halves.into_iter().map(|g| (g, 1)).collect::<Vec<_>>());
}

#[test]
fn many_roots() {
    let ring = PolyRing::new(PrimeField::new(1_073_741_789).unwrap(), "x");
    let mut list: Vec<u64> = (0..300).map(|i| i * i * 7919 % 1_073_741_789).collect();
    list.sort();
    list.dedup();
    let f = ring.from_roots(&list, &NONE).unwrap();
    let found = roots(&ring, &f, &NONE).unwrap();
    assert_eq!(found, list.iter().map(|&r| (r, 1)).collect::<Vec<_>>());
    let twice = ring.mul(&f, &ring.from_integers([-(list[3] as i64), 1]));
    assert_eq!(roots(&ring, &twice, &NONE).unwrap()[3], (list[3], 2));
}

#[test]
fn limits_stop_the_work() {
    let ring = PolyRing::new(PrimeField::new(1_073_741_789).unwrap(), "x");
    let f = random_poly(&ring, &mut Random::new(3), 300);
    let limits = Limits::none().with_seconds(0.0).unwrap();
    assert!(matches!(factor(&ring, &f, &limits), Err(Error::Stopped(_))));
    assert!(matches!(is_irreducible(&ring, &f, &limits), Err(Error::Stopped(_))));
}
