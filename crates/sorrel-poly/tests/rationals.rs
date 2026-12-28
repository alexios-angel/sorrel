//! Decompositions, Sturm's chain, falling powers, and polynomials at other places.

use sorrel_base::{Error, Limits, Random};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{Integers, QQ, Rationals, Ring, ZZ};
use std::collections::{BTreeMap, BTreeSet};
use std::iter::repeat_n;

static NONE: Limits = Limits::none();

fn small(random: &mut Random, bound: usize) -> i64 {
    random.below(2 * bound + 1) as i64 - bound as i64
}

/// A polynomial of exactly this degree with small coefficients.
fn random_poly(random: &mut Random, degree: usize) -> Poly<Integers> {
    let mut f: Vec<i64> = (0..degree).map(|_| small(random, 5)).collect();
    f.push([1, 1, -1, 2, 3, -6][random.below(6)]);
    PolyRing::new(ZZ, "x").from_integers(f)
}

fn fraction(above: i64, below: i64) -> Fraction {
    Fraction::new(Integer::from(above), Integer::from(below)).unwrap()
}

/// The polynomial, divided by a number.
fn fractions(f: &[Integer], below: i64) -> Poly<Rationals> {
    f.iter().map(|c| &Fraction::from(c.clone()) * &fraction(1, below)).collect()
}

/// The first part of the second of the third and so on.
fn join<R: Ring>(ring: &PolyRing<R>, parts: &[Poly<R>]) -> Poly<R> {
    let (last, others) = parts.split_last().unwrap();
    others.iter().rev().fold(last.clone(), |x, f| ring.compose(f, &x, &NONE).unwrap())
}

/// The degrees above 1, sorted. By Ritt's theorem all ways to take a polynomial apart completely agree in them.
fn degrees<E>(parts: &[Vec<E>]) -> Vec<usize> {
    let mut degrees: Vec<_> = parts.iter().map(|f| f.len() - 1).filter(|&d| d > 1).collect();
    degrees.sort_unstable();
    degrees
}

#[test]
fn decompositions() {
    let (whole, ring) = (PolyRing::new(ZZ, "x"), PolyRing::new(QQ, "x"));
    let mut random = Random::new(3);
    let shapes: [&[usize]; 9] =
        [&[2, 2], &[2, 3], &[3, 2], &[2, 2, 2], &[5, 2], &[2, 5], &[3, 3], &[2, 3, 2], &[7]];
    for round in 0..90 {
        let made: Vec<_> = shapes[round % 9].iter().map(|&d| random_poly(&mut random, d)).collect();
        let f = join(&whole, &made);
        let parts = whole.decompose(&f, &NONE).unwrap();
        assert_eq!(join(&whole, &parts), f);
        assert_eq!(degrees(&parts), degrees(&made), "{}", whole.text(&f));
        for part in &parts[1..] {
            let (content, _) = whole.primitive_part(part);
            assert!(content.is_one() && part[0].is_zero(), "{}", whole.text(part));
        }

        let f = fractions(&f, 6);
        let parts = ring.decompose(&f, &NONE).unwrap();
        assert_eq!(join(&ring, &parts), f);
        assert_eq!(degrees(&parts), degrees(&made));
        assert!(parts[1..].iter().all(|h| h[0].is_zero() && h[h.len() - 1] == Fraction::ONE));
    }
    for f in [vec![], vec![Integer::from(3)], vec![Integer::from(3), Integer::from(2)]] {
        assert_eq!(whole.decompose(&f, &NONE), Ok(vec![f]));
    }
}

/// A polynomial of degree 4 is g(x^2 + a/2 x) exactly if its coefficients fulfil one equation.
#[test]
fn which_quartics_can_be_taken_apart() {
    let whole = PolyRing::new(ZZ, "x");
    let mut found = 0;
    for (a, b, c) in
        (-4..=4).flat_map(|a| (-6..=6).flat_map(move |b| (-9..=9).map(move |c| (a, b, c))))
    {
        let parts = whole.decompose(&whole.from_integers([7, c, b, a, 1]), &NONE).unwrap();
        let is_split = 8 * c == a * (4 * b - a * a);
        assert_eq!(parts.len(), 1 + usize::from(is_split), "{a} {b} {c}");
        found += usize::from(is_split);
    }
    assert!(found > 40, "{found}");
}

/// How often the sign changes in the chain at a place.
fn changes(ring: &PolyRing<Rationals>, chain: &[Poly<Rationals>], at: i64) -> usize {
    let at = Fraction::from(Integer::from(at));
    let values = chain.iter().map(|f| ring.value(f, &at)).filter(|value| !value.is_zero());
    let signs: Vec<_> = values.map(|value| value.is_negative()).collect();
    signs.windows(2).filter(|pair| pair[0] != pair[1]).count()
}

/// Checks the chain of a polynomial with a root at the half of each of these odd numbers.
fn check_chain(ring: &PolyRing<Rationals>, roots: &BTreeSet<i64>, times: usize) {
    // This factor has no real roots.
    let mut f = ring.from_integers([3, 1, 1]);
    for root in roots.iter().flat_map(|&root| repeat_n(root, times)) {
        f = ring.mul(&f, &ring.from_integers([-root, 2]));
    }
    let chain = ring.sturm(&f, &NONE).unwrap();
    for (from, to) in [(-20, 20), (-3, 2), (0, 9), (-8, -1)] {
        let count = changes(ring, &chain, from) - changes(ring, &chain, to);
        assert_eq!(count, roots.range(2 * from..2 * to).count(), "{roots:?} from {from} to {to}");
    }
    assert_eq!(chain[1], ring.derivative(&chain[0]));
    for three in chain.windows(3) {
        let (_, rest) = ring.div_rem_by_unit(&three[0], &three[1], &NONE).unwrap();
        assert_eq!(three[2], ring.negate(&rest));
    }
}

#[test]
fn chains_of_sturm() {
    let ring = PolyRing::new(QQ, "x");
    let mut random = Random::new(4);
    for round in 0..60 {
        let roots = (0..random.below(6)).map(|_| 2 * small(&mut random, 5) + 1).collect();
        check_chain(&ring, &roots, 1 + round % 3);
    }
    assert_eq!(ring.sturm(&[], &NONE), Ok(vec![vec![]]));
    assert_eq!(ring.sturm(&ring.from_integers([-4]), &NONE), Ok(vec![ring.one()]));
}

/// The parts of the product of all x - r. The numbers that come at least t times are cut into runs of
/// neighbours, for each t. A run of length k from r on is the falling power k of x - r.
fn by_runs(ring: &PolyRing<Rationals>, roots: &[i64]) -> Vec<(Poly<Rationals>, usize)> {
    let mut counts = BTreeMap::new();
    roots.iter().for_each(|r| *counts.entry(*r).or_insert(0) += 1);
    let mut parts = BTreeMap::new();
    for times in 1..=roots.len() {
        let layer: Vec<i64> =
            counts.iter().filter(|(_, count)| **count >= times).map(|(r, _)| *r).collect();
        for run in layer.chunk_by(|a, b| a + 1 == *b) {
            let part = parts.entry(run.len()).or_insert_with(|| ring.one());
            *part = ring.mul(part, &ring.from_integers([-run[0], 1]));
        }
    }
    parts.into_iter().map(|(count, part)| (part, count)).collect()
}

#[test]
fn falling_powers() {
    let ring = PolyRing::new(QQ, "x");
    let mut random = Random::new(5);
    for _ in 0..80 {
        let roots: Vec<i64> = (0..random.below(12)).map(|_| small(&mut random, 4)).collect();
        let linear = roots.iter().map(|r| ring.from_integers([-r, 1]));
        let f = linear.fold(ring.from_integers([3]), |f, factor| ring.mul(&f, &factor));
        assert_eq!(ring.factorial_factors(&f, &NONE).unwrap(), by_runs(&ring, &roots), "{roots:?}");
    }
    assert!(matches!(ring.factorial_factors(&[], &NONE), Err(Error::Invalid(_))));
}

/// Compares values of q^n * f(p / q) with the definition.
fn check_transform(ring: &PolyRing<Rationals>, [f, p, q]: &[Poly<Rationals>; 3]) {
    let moved = ring.transform(f, p, q, &NONE).unwrap();
    for at in (-3..=3).map(|n| fraction(n, 5)) {
        let [above, below] = [p, q].map(|f| ring.value(f, &at));
        if let Ok(place) = above.divide(&below) {
            let scale = below.power(f.len() as i64 - 1).unwrap();
            assert_eq!(ring.value(&moved, &at), &scale * &ring.value(f, &place));
        }
    }
}

#[test]
fn polynomials_at_other_places() {
    let ring = PolyRing::new(QQ, "x");
    let mut random = Random::new(6);
    for degree in 0..12 {
        let all = [degree, 2, 1].map(|d| fractions(&random_poly(&mut random, d), 7));
        check_transform(&ring, &all);
        let a = fraction(small(&mut random, 9), 4);
        let shifted = ring.shift(&all[0], &a, &NONE).unwrap();
        for at in (-3..=3).map(|n| fraction(n, 5)) {
            assert_eq!(ring.value(&shifted, &at), ring.value(&all[0], &(&at + &a)));
        }
    }
    let none = ring.zero();
    assert_eq!(ring.transform(&none, &ring.one(), &ring.one(), &NONE), Ok(ring.zero()));
}
