//! Real roots, compared with polynomials whose roots are known, and with Sturm's chain.

use sorrel_base::{Error, Limits, Random, Stop};
use sorrel_factor::{Interval, RootSearch, count_real_roots, real_roots, refine_root};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::{Integers, QQ, Rationals, Ring, ZZ};
use std::cmp::Ordering;

static NONE: Limits = Limits::none();

fn ring() -> PolyRing<Integers> {
    PolyRing::new(ZZ, "x")
}

fn poly(f: &[i64]) -> Poly<Integers> {
    ring().from_integers(f.iter().copied())
}

fn fraction(above: i64, below: i64) -> Fraction {
    Fraction::new(Integer::from(above), Integer::from(below)).unwrap()
}

/// A real number that fractions can be compared with: a fraction, or a square root with a sign.
#[derive(Clone, Debug)]
enum Number {
    Fraction(i64, i64),
    Root { sign: i64, square: i64 },
}

impl Number {
    fn compare(&self, x: &Fraction) -> Ordering {
        match *self {
            Number::Fraction(above, below) => fraction(above, below).cmp(x),
            // The larger x is, the larger is x times its size.
            Number::Root { sign, square } => Fraction::from(sign * square).cmp(&(x * &x.abs())),
        }
    }

    fn about(&self) -> f64 {
        match *self {
            Number::Fraction(above, below) => above as f64 / below as f64,
            Number::Root { sign, square } => sign as f64 * (square as f64).sqrt(),
        }
    }

    fn is_from_to(&self, search: &RootSearch) -> bool {
        search.from.as_ref().is_none_or(|from| self.compare(from).is_ge())
            && search.to.as_ref().is_none_or(|to| self.compare(to).is_le())
    }
}

/// Some numbers, sorted, each with the exponent of its factor.
type Known = Vec<(Number, usize)>;

/// A polynomial with known real roots.
fn known(random: &mut Random) -> (Poly<Integers>, Known) {
    let (ring, mut roots) = (ring(), Known::new());
    let mut f = poly(&[[3, 1, 1], [-2, 0, 0], [1, 0, 0]][random.below(3)]);
    let fractions = [(0, 1), (1, 1), (-1, 1), (2, 1), (-5, 2), (7, 3), (12, 5), (-1, 9), (40, 1)];
    for (above, below) in fractions {
        if random.below(3) == 0 {
            let times = 1 + random.below(3);
            f = ring.mul(&f, &ring.power(&poly(&[-above, below]), times as u64));
            roots.push((Number::Fraction(above, below), times));
        }
    }
    for square in [2, 3, 5, 6] {
        if random.below(3) == 0 {
            let times = 1 + random.below(2);
            f = ring.mul(&f, &ring.power(&poly(&[-square, 0, 1]), times as u64));
            roots.extend([-1, 1].map(|sign| (Number::Root { sign, square }, times)));
        }
    }
    roots.sort_by(|(a, _), (b, _)| a.about().total_cmp(&b.about()));
    (f, roots)
}

/// Checks the intervals against the roots that they are for.
fn check(f: &Poly<Integers>, roots: &Known, search: &RootSearch) {
    let expected: Known =
        roots.iter().filter(|(root, _)| root.is_from_to(search)).cloned().collect();
    let found = real_roots(&ring(), f, search, &NONE).unwrap();
    assert_eq!(found.len(), expected.len(), "{} {search:?}", ring().text(f));
    for (([u, v], times), (root, exponent)) in found.iter().zip(&expected) {
        let is_exact = u == v && root.compare(u).is_eq();
        assert!(
            is_exact || (root.compare(u).is_gt() && root.compare(v).is_lt()),
            "{root:?} {u} {v}"
        );
        assert_eq!(times, exponent, "{root:?}");
        assert!(search.eps.as_ref().is_none_or(|eps| v - u < *eps));
        assert!([u, v].iter().all(|end| Number::is_from_to(&as_number(end), search)));
    }
    assert!(found.windows(2).all(|pair| pair[0].0[1] <= pair[1].0[0]), "{found:?}");
    let count = count_real_roots(&ring(), f, search.from.as_ref(), search.to.as_ref(), &NONE);
    assert_eq!(count, Ok(expected.len()), "{} {search:?}", ring().text(f));
}

fn as_number(x: &Fraction) -> Number {
    Number::Fraction(x.numerator().to_i64().unwrap(), x.denominator().to_i64().unwrap())
}

/// A range that begins or ends at places where many of the polynomials have a root.
fn range(random: &mut Random) -> [Option<Fraction>; 2] {
    let places = [(-3, 1), (-1, 1), (-1, 9), (0, 1), (1, 1), (7, 5), (7, 3), (40, 1), (99, 2)];
    let [mut from, mut to] = [(); 2].map(|()| {
        let (above, below) = places[random.below(places.len())];
        (random.below(3) > 0).then(|| fraction(above, below))
    });
    if from > to && to.is_some() {
        std::mem::swap(&mut from, &mut to);
    }
    [from, to]
}

#[test]
fn polynomials_with_known_roots() {
    let mut random = Random::new(1);
    for round in 0..150 {
        let (f, roots) = known(&mut random);
        let [from, to] = range(&mut random);
        let eps = (round % 3 == 0).then(|| fraction(1, 1000));
        check(&f, &roots, &RootSearch::default());
        check(&f, &roots, &RootSearch { from, to, eps });
    }
}

/// How often the sign changes in Sturm's chain at a place.
fn changes(chain: &[Poly<Rationals>], at: &Fraction) -> usize {
    let ring = PolyRing::new(QQ, "x");
    let values = chain.iter().map(|f| ring.value(f, at)).filter(|value| !value.is_zero());
    let signs: Vec<_> = values.map(|value| value.is_negative()).collect();
    signs.windows(2).filter(|pair| pair[0] != pair[1]).count()
}

/// Compares the roots of any polynomial with the count that Sturm's theorem gives.
fn check_with_chain(f: &Poly<Integers>) -> usize {
    let as_fractions: Vec<_> = f.iter().cloned().map(Fraction::from).collect();
    let chain = PolyRing::new(QQ, "x").sturm(&as_fractions, &NONE).unwrap();
    // More than the roots from u, without u, up to v.
    let count = |u: &Fraction, v: &Fraction| changes(&chain, u) - changes(&chain, v);
    let found = real_roots(&ring(), f, &RootSearch::default(), &NONE).unwrap();
    let far = Fraction::from(Integer::from(10).power(40));
    assert_eq!(found.len(), count(&-far.clone(), &far), "{}", ring().text(f));
    for ([u, v], _) in &found {
        let is_end_a_root = PolyRing::new(QQ, "x").value(&chain[0], v).is_zero();
        let inside = count(u, v) - usize::from(u != v && is_end_a_root);
        assert_eq!(inside, usize::from(u != v), "{} {u} {v}", ring().text(f));
        assert!(u != v || is_end_a_root);
        assert_eq!(count_real_roots(&ring(), f, Some(u), Some(&far), &NONE).unwrap(), {
            count(u, &far) + usize::from(PolyRing::new(QQ, "x").value(&chain[0], u).is_zero())
        });
    }
    found.len()
}

#[test]
fn any_polynomials() {
    let mut random = Random::new(2);
    let mut found = 0;
    for round in 0..400 {
        let size = [3, 50, 1_000_000][round % 3];
        let mut number = || random.below(2 * size + 1) as i64 - size as i64;
        let mut f: Vec<i64> = (0..=round % 14).map(|_| number()).collect();
        f.push(1 + number().abs());
        found += check_with_chain(&poly(&f));
    }
    // A random polynomial of degree n has about 2 / pi * ln n real roots.
    assert!(found > 600, "{found}");
}

#[test]
fn roots_that_are_close_together() {
    let ring = ring();
    // x^12 - 2 (100 x - 1)^2 has two roots near 1/100 that differ by about 10^-13.
    let close = ring
        .sub(&ring.power(&poly(&[0, 1]), 12), &ring.mul(&poly(&[2]), &poly(&[1, -200, 10_000])));
    assert_eq!(check_with_chain(&close), 4);
    let many = (1..=20).fold(poly(&[1]), |f, n| ring.mul(&f, &poly(&[-n, 1])));
    assert_eq!(check_with_chain(&many), 20);
    // Chebyshev's polynomials have all their roots between -1 and 1.
    let (mut last, mut chebyshev) = (poly(&[1]), poly(&[0, 1]));
    for _ in 1..25 {
        let next = ring.sub(&ring.mul(&poly(&[0, 2]), &chebyshev), &last);
        last = std::mem::replace(&mut chebyshev, next);
    }
    assert_eq!(check_with_chain(&chebyshev), 25);
}

#[test]
fn shorter_intervals() {
    let f = poly(&[-3, 0, 1]);
    let refine = |interval: [i64; 2], eps: Option<Fraction>, steps| {
        let interval: Interval = interval.map(Fraction::from);
        refine_root(&ring(), &f, &interval, eps.as_ref(), steps, &NONE)
    };
    let text = |interval: Interval| interval.map(|end| end.to_string()).join(" ");
    let eps = Some(fraction(1, 100));
    assert_eq!(refine([1, 2], eps.clone(), None).map(text).unwrap(), "19/11 26/15");
    assert_eq!(refine([-1, -2], eps.clone(), None).map(text).unwrap(), "-26/15 -19/11");
    assert_eq!(refine([1, 2], None, None).map(text).unwrap(), "1 2");
    let steps = [1, 2, 3].map(|steps| refine([1, 2], None, Some(steps)).map(text).unwrap());
    assert_eq!(steps, ["3/2 2", "5/3 2", "5/3 7/4"]);
    assert_eq!(refine([1, 2], eps.clone(), Some(1)).map(text).unwrap(), "3/2 2");
    assert_eq!(refine([5, 5], eps, Some(3)).map(text).unwrap(), "5 5");
    for wrong in [[-2, 2], [-1, 1], [0, 1], [2, 3]] {
        assert!(matches!(refine(wrong, None, Some(1)), Err(Error::Invalid(_))), "{wrong:?}");
    }
    let from_a_root = [0, 1].map(Fraction::from);
    let half = refine_root(&ring(), &poly(&[0, -1, 2]), &from_a_root, None, Some(9), &NONE);
    assert_eq!(half.map(text).unwrap(), "1/2 1/2");
}

/// The root between two others is found, whichever end comes first.
#[test]
fn intervals_that_end_at_roots() {
    let roots = [(-3, 1), (-5, 2), (-1, 1), (1, 2), (1, 1), (7, 3)];
    let factors = roots.map(|(above, below)| poly(&[-above, below]));
    let f = factors.iter().fold(ring().one(), |f, g| ring().mul(&f, g));
    let refine = |ends: [usize; 2], steps| {
        let ends = ends.map(|i| fraction(roots[i].0, roots[i].1));
        refine_root(&ring(), &f, &ends, None, Some(steps), &NONE).unwrap()
    };
    for (ends, inside) in [([0, 2], 1), ([2, 0], 1), ([3, 5], 4), ([5, 3], 4)] {
        let root = &fraction(roots[inside].0, roots[inside].1);
        for [u, v] in (0..20).map(|steps| refine(ends, steps)) {
            assert!((u < *root && *root < v) || (u == *root && v == *root), "{u} {v}");
        }
    }
}

#[test]
fn odd_questions() {
    let (none, all) = (poly(&[]), RootSearch::default());
    assert!(matches!(real_roots(&ring(), &none, &all, &NONE), Err(Error::Invalid(_))));
    assert!(matches!(count_real_roots(&ring(), &none, None, None, &NONE), Err(Error::Invalid(_))));
    assert_eq!(real_roots(&ring(), &poly(&[7]), &all, &NONE), Ok(vec![]));
    let (one, two) = (fraction(1, 1), fraction(2, 1));
    let f = poly(&[-1, 1]);
    let upside_down = count_real_roots(&ring(), &f, Some(&two), Some(&one), &NONE);
    assert!(matches!(upside_down, Err(Error::Invalid(_))));
    assert_eq!(count_real_roots(&ring(), &f, Some(&one), Some(&one), &NONE), Ok(1));
    let search = RootSearch { eps: Some(Fraction::ZERO), ..RootSearch::default() };
    assert!(matches!(real_roots(&ring(), &f, &search, &NONE), Err(Error::Invalid(_))));
    let limits = Limits::none().with_seconds(0.0).unwrap();
    let stopped = real_roots(&ring(), &poly(&[-2, 0, 1]), &all, &limits);
    assert_eq!(stopped, Err(Error::Stopped(Stop::Time)));
}
