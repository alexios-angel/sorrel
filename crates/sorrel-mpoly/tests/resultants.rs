//! Resultants and subresultants, checked against the determinants that define them.

mod common;

use common::{NONE, ORDERS, check_form, names, random_poly};
use sorrel_base::{Error, Limits, Random, Stop};
use sorrel_mpoly::{MPoly, MPolyRing, Multivariate, Order};
use sorrel_ring::{Domain, PrimeField, QQ, Ring, ZZ};

type Row<E> = Vec<MPoly<E>>;

/// The determinant by its first column.
fn determinant<R: Domain + Multivariate>(
    ring: &MPolyRing<R>,
    rows: &[Row<R::Element>],
) -> MPoly<R::Element> {
    let mut sum = ring.zero();
    if rows.is_empty() {
        return ring.one();
    }
    for i in (0..rows.len()).filter(|&i| !ring.is_zero(&rows[i][0])) {
        let others = rows.iter().enumerate().filter(|(k, _)| *k != i);
        let minor: Vec<_> = others.map(|(_, row)| row[1..].to_vec()).collect();
        let part = ring.mul(&rows[i][0], &determinant(ring, &minor));
        sum = if i % 2 == 0 { ring.add(&sum, &part) } else { ring.sub(&sum, &part) };
    }
    sum
}

/// The coefficients in the first variable from the highest power down, as if this were the degree.
fn list<R: Multivariate>(
    ring: &MPolyRing<R>,
    f: &MPoly<R::Element>,
    degree: usize,
) -> Row<R::Element> {
    let mut list = vec![ring.zero(); degree + 1];
    for (e, c) in ring.coefficients_in(f, 0).unwrap() {
        list[degree - e as usize] = c;
    }
    list
}

/// The degree in the first variable.
fn degree<R: Ring>(ring: &MPolyRing<R>, f: &MPoly<R::Element>) -> usize {
    ring.degrees(f).map_or(0, |degrees| degrees[0] as usize)
}

/// The coefficient of the power i in the subresultant with this index, from its definition: the rows are
/// both polynomials times powers of the variable, and the last column is replaced by the coefficients of
/// this power (Ducos, "Optimizations of the subresultant algorithm", 2000).
fn by_the_book<R: Domain + Multivariate>(
    ring: &MPolyRing<R>,
    [f, g]: [&Row<R::Element>; 2],
    index: usize,
    i: usize,
) -> MPoly<R::Element> {
    let (m, n) = (f.len() - 1, g.len() - 1);
    let size = m + n - 2 * index;
    let shifts = |f: &Row<R::Element>, count: usize| -> Vec<Row<R::Element>> {
        // The entry for a power, when the polynomial is multiplied with another power.
        let entry = |shift: usize, power: usize| match (shift + f.len()).checked_sub(power + 1) {
            Some(place) if power >= shift => f[place].clone(),
            _ => ring.zero(),
        };
        let row = |shift: usize| {
            let powers = (1..size).map(|column| m + n - index - column).chain([i]);
            powers.map(|power| entry(shift, power)).collect()
        };
        (0..count).rev().map(row).collect()
    };
    determinant(ring, &[shifts(f, n - index), shifts(g, m - index)].concat())
}

fn check<R: Domain + Multivariate>(
    ring: &MPolyRing<R>,
    f: &MPoly<R::Element>,
    g: &MPoly<R::Element>,
) {
    let resultant = ring.resultant(f, g, 0, &NONE).unwrap();
    check_form(ring, &resultant);
    if ring.is_zero(f) || ring.is_zero(g) {
        assert!(ring.is_zero(&resultant));
        return;
    }
    let lists = [f, g].map(|f| list(ring, f, degree(ring, f)));
    assert!(resultant == by_the_book(ring, [&lists[0], &lists[1]], 0, 0));
    let last = check_chain(ring, f, g);
    // The chain ends when a remainder is 0 or has no variable any more.
    assert_eq!(degree(ring, &last) == 0, !ring.is_zero(&resultant));
}

/// Checks all subresultants of two polynomials that aren't 0, and gives the last one.
fn check_chain<R: Domain + Multivariate>(
    ring: &MPolyRing<R>,
    f: &MPoly<R::Element>,
    g: &MPoly<R::Element>,
) -> MPoly<R::Element> {
    let mut chain = ring.subresultants(f, g, 0, &NONE).unwrap();
    let (first, second) = if degree(ring, f) < degree(ring, g) { (g, f) } else { (f, g) };
    assert!(chain[0] == *first && chain[1] == *second);
    let lists = [first, second].map(|f| list(ring, f, degree(ring, f)));
    for pair in chain[1..].windows(2) {
        // After a polynomial of degree d comes the subresultant with the index d - 1.
        let index = degree(ring, &pair[0]) - 1;
        let found = list(ring, &pair[1], index);
        for (i, c) in found.iter().rev().enumerate() {
            assert!(*c == by_the_book(ring, [&lists[0], &lists[1]], index, i));
        }
    }
    chain.swap_remove(chain.len() - 1)
}

fn check_ring<R: Domain + Multivariate>(base: &R, random: &mut Random, digits: usize) {
    // How many terms, and the largest exponents.
    let shapes: [([usize; 2], &[usize]); 6] = [
        ([4, 4], &[3]),
        ([3, 3], &[3, 1]),
        ([5, 2], &[3, 2]),
        ([2, 4], &[1, 2, 1]),
        ([3, 2], &[4, 1]),
        ([2, 3], &[0, 3]),
    ];
    for (order, (counts, largest)) in
        ORDERS.into_iter().flat_map(|order| shapes.map(|shape| (order, shape)))
    {
        let ring = MPolyRing::new(base.clone(), names(largest.len()), order).unwrap();
        for _ in 0..10 {
            let [f, g] = counts.map(|n| random_poly(&ring, random, n, largest, digits));
            check(&ring, &f, &g);
            check(&ring, &g, &f);
            check_discriminant(&ring, &f);
        }
    }
}

/// The discriminant times the highest coefficient is the determinant for the polynomial and its
/// derivative, up to the sign.
fn check_discriminant<R: Domain + Multivariate>(ring: &MPolyRing<R>, f: &MPoly<R::Element>) {
    let discriminant = ring.discriminant(f, 0, &NONE).unwrap();
    let n = degree(ring, f);
    if n == 0 {
        assert!(ring.is_zero(&discriminant));
        return;
    }
    let slope = ring.derivative(f, 0).unwrap();
    let lists = [list(ring, f, n), list(ring, &slope, n - 1)];
    let expected = by_the_book(ring, [&lists[0], &lists[1]], 0, 0);
    let found = ring.mul(&discriminant, &lists[0][0]);
    let is_odd = n * (n - 1) / 2 % 2 == 1;
    assert!(if is_odd { ring.negate(&found) } else { found } == expected);
}

#[test]
fn over_several_rings() {
    let mut random = Random::new(71);
    check_ring(&ZZ, &mut random, 1);
    check_ring(&ZZ, &mut random, 3);
    check_ring(&QQ, &mut random, 1);
    for p in [2, 3, 5, 101, u64::MAX - 58] {
        check_ring(&PrimeField::new(p).unwrap(), &mut random, 1);
    }
}

/// Over a field with two elements, degrees fall by more than one all the time.
#[test]
fn all_pairs_of_small_polynomials() {
    let ring = MPolyRing::new(PrimeField::new(2).unwrap(), ["x", "y"], Order::Lex).unwrap();
    let monomials = [[4, 0], [2, 1], [2, 0], [1, 0], [0, 1], [0, 0]];
    let poly = |n: usize| {
        let there = monomials.iter().enumerate().filter(|(i, _)| n >> i & 1 == 1);
        ring.from_terms(there.map(|(_, exponents)| (*exponents, 1))).unwrap()
    };
    let all: Vec<_> = (0..64).map(poly).collect();
    all.iter().for_each(|f| all.iter().for_each(|g| check(&ring, f, g)));
    all.iter().for_each(|f| check_discriminant(&ring, f));
}

#[test]
fn products_and_common_roots() {
    let mut random = Random::new(72);
    let ring = MPolyRing::new(ZZ, names(3), Order::Grevlex).unwrap();
    for i in [0, 1, 2] {
        let [f, g, h] = [0; 3].map(|_| random_poly(&ring, &mut random, 5, &[2, 2, 2], 1));
        let with = |f: &MPoly<_>, g: &MPoly<_>| ring.resultant(f, g, i, &NONE).unwrap();
        assert!(with(&ring.mul(&f, &g), &h) == ring.mul(&with(&f, &h), &with(&g, &h)));
        assert_eq!(ring.degrees(&with(&f, &h)).map_or(0, |degrees| degrees[i]), 0);
        if ring.degrees(&h).is_some_and(|degrees| degrees[i] > 0) {
            assert!(ring.is_zero(&with(&ring.mul(&f, &h), &ring.mul(&g, &h))));
        }
    }
}

#[test]
fn simple_cases() {
    let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    let (zero, two) = (ring.zero(), ring.constant(2.into()));
    let text = |f, g| ring.text(&ring.resultant(f, g, 0, &NONE).unwrap());
    assert_eq!([text(&zero, &x), text(&x, &zero), text(&two, &two)], ["0", "0", "1"]);
    let square = ring.power(&x, 3);
    assert_eq!([text(&square, &two), text(&two, &square)], ["8", "8"]);
    assert_eq!([text(&x, &y), text(&y, &square)], ["y", "y**3"]);
    assert!(ring.resultant(&x, &y, 2, &NONE).is_err());
    assert_eq!(ring.subresultants(&zero, &zero, 0, &NONE), Ok(vec![]));
    assert_eq!(ring.subresultants(&zero, &x, 0, &NONE), Ok(vec![x.clone()]));
    // No list can have so many coefficients.
    let far = ring.power(&x, 1 << 60);
    let result = ring.resultant(&far, &ring.add(&x, &y), 0, &NONE);
    assert!(matches!(result, Err(Error::Stopped(Stop::Memory))));
}

#[test]
fn limits_stop_a_long_chain() {
    let mut random = Random::new(73);
    let ring = MPolyRing::new(ZZ, names(3), Order::Lex).unwrap();
    let [f, g] = [60, 60].map(|n| random_poly(&ring, &mut random, n, &[12, 12, 12], 1));
    let started = std::time::Instant::now();
    let limits = Limits::none().with_seconds(0.05).unwrap();
    assert_eq!(ring.resultant(&f, &g, 0, &limits), Err(Error::Stopped(Stop::Time)));
    assert!(started.elapsed().as_secs_f64() < 0.5);
}
