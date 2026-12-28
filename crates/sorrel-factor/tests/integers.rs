//! Factoring over the integers and the fractions, checked in a second way each time.

use sorrel_base::{Error, Limits, Random};
use sorrel_factor::square_free;
use sorrel_factor::{Factorization, cyclotomic, factor, is_cyclotomic, is_irreducible, roots};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{Integers, PrimeField, QQ, Ring, ZZ};

const NONE: Limits = Limits::none();

fn ring() -> PolyRing<Integers> {
    PolyRing::new(ZZ, "x")
}

fn poly(list: &[i64]) -> Poly<Integers> {
    ring().from_integers(list.iter().copied())
}

fn multiply(f: &[Integer], g: &[Integer]) -> Poly<Integers> {
    ring().multiply(f, g, &NONE).unwrap()
}

/// The factors as they are expected: sorted in the fixed order.
fn sorted(mut factors: Vec<(Poly<Integers>, usize)>) -> Vec<(Poly<Integers>, usize)> {
    let key = |(f, e): &(Poly<Integers>, usize)| (f.len(), *e, f.iter().rev().cloned().collect());
    factors.sort_by_key(|pair| -> (usize, usize, Vec<Integer>) { key(pair) });
    factors
}

/// Factors f, and checks that the factors multiply out to it and are the expected ones.
fn check(f: &[Integer], unit: i64, expected: Vec<(Poly<Integers>, usize)>) {
    let (ring, f) = (ring(), f.to_vec());
    let factors = factor(&ring, &f, &NONE).unwrap();
    assert_eq!(factors.product(&ring, &NONE).as_ref(), Ok(&f), "{}", ring.text(&f));
    let expected = Factorization { unit: Integer::from(unit), factors: sorted(expected) };
    assert_eq!(factors, expected, "{}", ring.text(&f));
}

#[test]
fn small_examples() {
    check(&poly(&[4, 0, 0, 0, 1]), 1, vec![(poly(&[2, -2, 1]), 1), (poly(&[2, 2, 1]), 1)]);
    check(&poly(&[6, 0, -6]), -6, vec![(poly(&[-1, 1]), 1), (poly(&[1, 1]), 1)]);
    check(&poly(&[1, 3, 2]), 1, vec![(poly(&[1, 1]), 1), (poly(&[1, 2]), 1)]);
    let f = multiply(&poly(&[0, 0, 1]), &multiply(&poly(&[1, 3, 3, 1]), &poly(&[1, 0, 1])));
    check(&f, 1, vec![(poly(&[0, 1]), 2), (poly(&[1, 1]), 3), (poly(&[1, 0, 1]), 1)]);
    check(&poly(&[]), 0, vec![]);
    check(&poly(&[5]), 5, vec![]);
    check(&poly(&[-1]), -1, vec![]);
    check(&poly(&[0, 3]), 3, vec![(poly(&[0, 1]), 1)]);
    check(&poly(&[-4, -2]), -2, vec![(poly(&[2, 1]), 1)]);
    check(&poly(&[1, 0, 1]), 1, vec![(poly(&[1, 0, 1]), 1)]);
    check(&poly(&[-2, 0, 0, 1]), 1, vec![(poly(&[-2, 0, 0, 1]), 1)]);
}

#[test]
fn large_coefficients() {
    let big = Integer::from(2).power(100);
    let f = vec![Integer::from(3), big.clone()];
    let g = vec![-Integer::from(2).power(90) - 1, Integer::ONE];
    let h = vec![big.clone() + 1, Integer::from(7), Integer::from(1) - &big];
    let product = multiply(&multiply(&f, &g), &h);
    let h = ring().primitive_part(&h).1;
    check(&product, -1, vec![(f, 1), (g, 1), (h, 1)]);
}

/// A random polynomial over the integers with no factors. It has none modulo a prime that doesn't
/// divide its highest coefficient, which the test of `sorrel_finite` shows.
fn irreducible(random: &mut Random, degree: usize, bits: u32) -> Poly<Integers> {
    let field = PrimeField::new(101).unwrap();
    let small = PolyRing::new(field, "x");
    loop {
        let numbers = random.digits(degree + 1, 0);
        let shift = |n: &u64| Integer::from(*n >> (64 - bits)) - Integer::from(1u64 << (bits - 1));
        let f = ring().trim(numbers.iter().map(shift).collect());
        let image: Vec<u64> = f.iter().map(|c| field.integer(c)).collect();
        let is_prime = sorrel_finite::is_irreducible(&small, &image, &NONE) == Ok(true);
        if f.len() == degree + 1 && image[degree] != 0 && is_prime && ring().content(&f).is_one() {
            return ring().primitive_part(&f).1;
        }
    }
}

/// The product of the powers.
fn product(factors: &[(Poly<Integers>, usize)]) -> Poly<Integers> {
    let power =
        |(g, e): &(Poly<Integers>, usize)| ring().power_within(g, *e as u64, &NONE).unwrap();
    factors.iter().fold(poly(&[1]), |f, pair| multiply(&f, &power(pair)))
}

#[test]
fn random_products() {
    let mut random = Random::new(7);
    for round in 0..300 {
        let mut expected: Vec<(Poly<Integers>, usize)> = Vec::new();
        for _ in 0..1 + random.below(4) {
            let (degree, bits) = (1 + random.below(7), 1 + random.below(30) as u32);
            let g = irreducible(&mut random, degree, bits);
            expected.push((g, 1 + random.below(3)));
        }
        expected.sort();
        expected.dedup_by(|a, b| a.0 == b.0);
        let unit = [1, -1, 6][round % 3];
        check(&ring().scaled(&product(&expected), &Integer::from(unit)), unit, expected);
    }
}

/// The polynomial whose roots are all sums of the square roots of the first primes with either sign,
/// which has no factors, but many modulo every prime.
fn swinnerton_dyer(count: usize) -> Poly<Integers> {
    let ring = ring();
    let mut f = ring.generator();
    for p in [2, 3, 5, 7, 11, 13].into_iter().take(count).map(Integer::from) {
        // f(x + s) = even + s odd for s^2 = p, by Horner's rule.
        let (mut even, mut odd) = (ring.zero(), ring.zero());
        for c in f.iter().rev() {
            let next = ring.add(&ring.moved_up(&even, 1), &ring.scaled(&odd, &p));
            odd = ring.add(&ring.moved_up(&odd, 1), &even);
            even = ring.add(&next, &ring.constant(c.clone()));
        }
        f = ring.sub(&multiply(&even, &even), &ring.scaled(&multiply(&odd, &odd), &p));
    }
    f
}

#[test]
fn many_factors_modulo_every_prime() {
    for count in 1..=6 {
        let f = swinnerton_dyer(count);
        check(&f, 1, vec![(f.clone(), 1)]);
        assert_eq!(is_irreducible(&ring(), &f, &NONE), Ok(true));
    }
    let (f, g) = (swinnerton_dyer(3), swinnerton_dyer(4));
    let h = poly(&[-5, 3]);
    check(&multiply(&multiply(&f, &g), &h), 1, vec![(f, 1), (g, 1), (h, 1)]);
}

/// f(x + a).
fn shifted(f: &[Integer], a: i64) -> Poly<Integers> {
    ring().compose(f, &poly(&[a, 1]), &NONE).unwrap()
}

#[test]
fn many_factors_by_lattices() {
    // Each Swinnerton-Dyer polynomial of degree 16 has 8 factors or more modulo every prime.
    let mut expected: Vec<_> = [0, 1, -3].map(|a| (shifted(&swinnerton_dyer(4), a), 1)).to_vec();
    expected.extend([poly(&[-7, 2]), poly(&[-2, 0, 3]), poly(&[7, 0, 5])].map(|g| (g, 1)));
    check(&product(&expected), 1, expected);
    // About half of the primes split each x^2 - k.
    let numbers = [2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22];
    let expected: Vec<_> = numbers.map(|k| (poly(&[-k, 0, 1]), 1)).to_vec();
    check(&ring().scaled(&product(&expected), &Integer::from(-3)), -3, expected);
    let linear: Vec<_> = (1..=24).map(|k| (poly(&[k * k - 50, 1]), 1)).collect();
    check(&product(&linear), 1, linear);
}

/// The divisors of n.
fn divisors(n: u64) -> Vec<u64> {
    (1..=n).filter(|d| n.is_multiple_of(*d)).collect()
}

#[test]
fn cyclotomic_factors() {
    for n in 1..=60 {
        let phi = |d: &u64| (cyclotomic(*d, &NONE).unwrap(), 1);
        let product = divisors(n).iter().fold(poly(&[1]), |f, d| multiply(&f, &phi(d).0));
        let minus = ring().sub(&ring().moved_up(&poly(&[1]), n as usize), &poly(&[1]));
        assert_eq!(product, minus, "x^{n} - 1");
        check(&minus, 1, divisors(n).iter().map(phi).collect());
        let odd = divisors(2 * n).into_iter().filter(|d| n % d != 0);
        let plus = ring().add(&ring().moved_up(&poly(&[1]), n as usize), &poly(&[1]));
        check(&plus, 1, odd.map(|d| phi(&d)).collect());
        assert_eq!(is_cyclotomic(&phi(&n).0, &NONE), Ok(true), "{n}");
        assert_eq!(is_cyclotomic(&ring().add(&phi(&n).0, &poly(&[0, 3])), &NONE), Ok(false));
    }
    let f = multiply(&cyclotomic(1155, &NONE).unwrap(), &swinnerton_dyer(3));
    check(&f, 1, vec![(cyclotomic(1155, &NONE).unwrap(), 1), (swinnerton_dyer(3), 1)]);
    assert_eq!(cyclotomic(0, &NONE).map_err(|_| ()), Err(()));
    assert_eq!(is_cyclotomic(&poly(&[1]), &NONE), Ok(false));
}

#[test]
fn x_to_the_1155_minus_1() {
    let f = ring().sub(&ring().moved_up(&poly(&[1]), 1155), &poly(&[1]));
    let phi = |d: &u64| (cyclotomic(*d, &NONE).unwrap(), 1);
    check(&f, 1, divisors(1155).iter().map(phi).collect());
}

fn fractions(list: &[(i64, i64)]) -> Vec<Fraction> {
    list.iter().map(|&(a, b)| Fraction::new(a, b).unwrap()).collect()
}

#[test]
fn over_the_fractions() {
    let rationals = PolyRing::new(QQ, "x");
    // (x / 2 + 1) (x - 1 / 3) = (x + 2) (3 x - 1) / 6
    let f =
        rationals.multiply(&fractions(&[(1, 1), (1, 2)]), &fractions(&[(-1, 3), (1, 1)]), &NONE);
    let factors = factor(&rationals, &f.unwrap(), &NONE).unwrap();
    assert_eq!(factors.unit, Fraction::new(1, 6).unwrap());
    let expected = [fractions(&[(2, 1), (1, 1)]), fractions(&[(-1, 1), (3, 1)])];
    assert_eq!(factors.factors, expected.map(|g| (g, 1)));
    let f = rationals.from_integers([4, 0, 0, 0, 1]);
    assert_eq!(factor(&rationals, &f, &NONE).unwrap().factors.len(), 2);
    let zero = factor(&rationals, &[], &NONE).unwrap();
    assert_eq!((zero.unit, zero.factors), (Fraction::from(0), vec![]));
    let parts = square_free(&rationals, &fractions(&[(-2, 3), (2, 3), (2, 3), (-2, 3)]), &NONE);
    let parts = parts.unwrap();
    assert_eq!(parts.unit, Fraction::new(-2, 3).unwrap());
    assert_eq!(
        parts.factors,
        [(fractions(&[(1, 1), (1, 1)]), 1), (fractions(&[(-1, 1), (1, 1)]), 2)]
    );
}

#[test]
fn roots_with_multiplicities() {
    let rationals = PolyRing::new(QQ, "x");
    // 5 (x - 3)^2 (2 x + 1) (x^2 + 1)
    let f = multiply(&multiply(&poly(&[9, -6, 1]), &poly(&[5, 10])), &poly(&[1, 0, 1]));
    let over: Vec<Fraction> = f.iter().map(|c| Fraction::from(c.clone())).collect();
    let expected = vec![(Fraction::new(-1, 2).unwrap(), 1), (Fraction::from(3), 2)];
    assert_eq!(roots(&rationals, &over, &NONE), Ok(expected));
    assert_eq!(roots(&ring(), &f, &NONE), Ok(vec![(Integer::from(3), 2)]));
    assert_eq!(roots(&ring(), &poly(&[0, 0, 0, 1]), &NONE), Ok(vec![(Integer::ZERO, 3)]));
    assert_eq!(roots(&ring(), &poly(&[2, 0, 1]), &NONE), Ok(vec![]));
    assert_eq!(roots(&ring(), &poly(&[7]), &NONE), Ok(vec![]));
    assert!(roots(&ring(), &[], &NONE).is_err());
}

#[test]
fn random_roots() {
    let mut random = Random::new(11);
    let rationals = PolyRing::new(QQ, "x");
    for _ in 0..200 {
        let mut expected: Vec<(Fraction, usize)> = Vec::new();
        for _ in 0..random.below(5) {
            let (a, b) = (random.below(41) as i64 - 20, 1 + random.below(9) as i64);
            expected.push((Fraction::new(a, b).unwrap(), 1 + random.below(3)));
        }
        expected.sort();
        expected.dedup_by(|a, b| a.0 == b.0);
        let line = |r: &Fraction| vec![-r.numerator().clone(), r.denominator().clone()];
        let lines: Vec<_> = expected.iter().map(|(r, e)| (line(r), *e)).collect();
        let degree = 2 + random.below(4);
        let f = multiply(&product(&lines), &irreducible(&mut random, degree, 10));
        let over: Vec<Fraction> = f.iter().map(|c| Fraction::from(c.clone())).collect();
        assert_eq!(roots(&rationals, &over, &NONE), Ok(expected), "{}", ring().text(&f));
    }
}

#[test]
fn square_free_parts() {
    let f = ring().scaled(&multiply(&poly(&[1, -2, 1]), &poly(&[1, 3, 3, 1])), &Integer::from(2));
    let parts = square_free(&ring(), &f, &NONE).unwrap();
    assert_eq!(parts.unit, Integer::from(2));
    assert_eq!(parts.factors, [(poly(&[-1, 1]), 2), (poly(&[1, 1]), 3)]);
    let mut random = Random::new(3);
    for _ in 0..100 {
        let degrees = [1 + random.below(4), 1 + random.below(4)];
        let g = irreducible(&mut random, degrees[0], 8);
        let h = multiply(&g, &irreducible(&mut random, degrees[1], 8));
        let f = multiply(&ring().power_within(&h, 2, &NONE).unwrap(), &g);
        let parts = square_free(&ring(), &f, &NONE).unwrap();
        assert_eq!(parts.product(&ring(), &NONE), Ok(f.clone()));
        assert!(parts.factors.windows(2).all(|pair| pair[0].1 < pair[1].1));
        for (part, _) in &parts.factors {
            let slope = ring().derivative(part);
            assert_eq!(ring().gcd(part, &slope, &NONE).unwrap().len(), 1);
        }
    }
}

#[test]
fn limits_stop_the_work() {
    let stop = Limits::none().with_seconds(0.0).unwrap();
    let f = multiply(&swinnerton_dyer(4), &swinnerton_dyer(3));
    assert!(matches!(factor(&ring(), &f, &stop), Err(Error::Stopped(_))));
}
