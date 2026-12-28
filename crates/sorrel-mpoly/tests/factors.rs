//! Factoring over the integers and the fractions, checked by multiplying out and by factoring the parts
//! that a product was made of.

mod common;

use common::{NONE, ORDERS, check_form, names, random_poly};
use sorrel_base::{Error, Limits, Random, Stop};
use sorrel_int::{Fraction, Integer};
use sorrel_mpoly::{Factorization, MPoly, MPolyRing, Order};
use sorrel_ring::{Integers, QQ, Rationals, Ring, ZZ};
use std::collections::{BTreeSet, HashMap};

type Poly = MPoly<Integer>;

/// The unit times all factors to their powers.
fn product(ring: &MPolyRing<Integers>, found: &Factorization<Integer>) -> Poly {
    let each = found.factors.iter().map(|(g, e)| ring.power(g, *e as u64));
    each.fold(ring.constant(found.unit.clone()), |all, g| ring.mul(&all, &g))
}

/// Checks the form of each factor, and that they multiply out to f.
fn check(ring: &MPolyRing<Integers>, f: &Poly, found: &Factorization<Integer>) {
    assert!(product(ring, found) == *f, "the factors of {} don't multiply out", ring.text(f));
    for (g, _) in &found.factors {
        check_form(ring, g);
        assert!(!g.coefficients()[0].is_negative());
        assert!(ring.primitive_part(g).0.is_one());
    }
}

/// The factors with their exponents, as a table.
fn table(found: &Factorization<Integer>) -> HashMap<Poly, usize> {
    let mut all = HashMap::new();
    found.factors.iter().for_each(|(g, e)| *all.entry(g.clone()).or_insert(0) += e);
    all
}

/// A random polynomial that is not a number.
fn piece(ring: &MPolyRing<Integers>, random: &mut Random, largest: &[usize]) -> Poly {
    loop {
        let count = 2 + random.below(4);
        let f = random_poly(ring, random, count, largest, 1);
        if ring.total_degree(&f).is_some_and(|d| d > 0) {
            return f;
        }
    }
}

/// The factors of a product are those of its parts, which are found in smaller problems.
#[test]
fn products_of_random_parts() {
    for seed in 0..60 {
        let mut random = Random::new(seed);
        let count = 2 + seed as usize % 3;
        let ring = MPolyRing::new(ZZ, names(count), ORDERS[seed as usize % 3]).unwrap();
        let largest = vec![2 + seed as usize % 2; count];
        let pieces: Vec<_> =
            (0..2 + seed % 2).map(|_| piece(&ring, &mut random, &largest)).collect();
        let (f, expected) = product_and_factors(&ring, &pieces);
        let found = ring.factor(&f, &NONE).unwrap();
        check(&ring, &f, &found);
        assert_eq!(table(&found), expected, "seed {seed}");
    }
}

/// The product of the pieces, every second one squared, and the factors that it has.
fn product_and_factors(
    ring: &MPolyRing<Integers>,
    pieces: &[Poly],
) -> (Poly, HashMap<Poly, usize>) {
    let mut f = ring.one();
    let mut expected = HashMap::new();
    for (i, g) in pieces.iter().enumerate() {
        let exponent = 1 + i % 2;
        f = ring.mul(&f, &ring.power(g, exponent as u64));
        for (h, e) in table(&ring.factor(g, &NONE).unwrap()) {
            *expected.entry(h).or_insert(0) += e * exponent;
        }
    }
    (f, expected)
}

/// Factors that are known, with leading coefficients of their own in every variable.
#[test]
fn known_factors() {
    let ring = MPolyRing::new(ZZ, ["x", "y", "z"], Order::Lex).unwrap();
    let cases = [
        ("x^2 - y^2", vec!["x - y", "x + y"]),
        ("x^4 + 4*y^4", vec!["x**2 - 2*x*y + 2*y**2", "x**2 + 2*x*y + 2*y**2"]),
        ("x^4 + y^4", vec!["x**4 + y**4"]),
        ("(x*y + 1)*(x*y^2 + y + 1)", vec!["x*y + 1", "x*y**2 + y + 1"]),
        ("(x*y*z + 1)*(x - y + 2*z)*(x + y + z)", vec!["x - y + 2*z", "x + y + z", "x*y*z + 1"]),
        ("(y*z + 3)*(x^2*y - z)*(x^2*z + y + 1)", vec!["y*z + 3", "x**2*y - z", "x**2*z + y + 1"]),
        ("x^2*y^3*z", vec!["z", "y", "x"]),
        ("(2*x*y + 3)^2*(x - 1)^3*(y - z)", vec!["y - z", "2*x*y + 3", "x - 1"]),
    ];
    for (text, factors) in cases {
        let f = parse(&ring, text);
        let found = ring.factor(&f, &NONE).unwrap();
        check(&ring, &f, &found);
        let texts: Vec<_> = found.factors.iter().map(|(g, _)| ring.text(g)).collect();
        assert_eq!(texts, factors, "{text}");
    }
}

/// A polynomial from a sum of products of powers of the variables and integers, with brackets.
fn parse(ring: &MPolyRing<Integers>, text: &str) -> Poly {
    let names = ring.variables().to_vec();
    let atom = |word: &str| match names.iter().position(|name| name == word) {
        Some(i) => ring.generator(i).unwrap(),
        None => ring.integer(&word.parse::<i64>().unwrap().into()),
    };
    expression(ring, &tokens(text), &mut 0, &atom)
}

/// The words and signs of a text.
fn tokens(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for c in text.chars().filter(|c| !c.is_whitespace()) {
        let joins = c.is_alphanumeric()
            && out.last().is_some_and(|last| last.chars().all(char::is_alphanumeric));
        if joins {
            out.last_mut().unwrap().push(c);
        } else {
            out.push(c.to_string());
        }
    }
    out
}

/// A sum of products, read from `tokens` at `at`.
fn expression(
    ring: &MPolyRing<Integers>,
    tokens: &[String],
    at: &mut usize,
    atom: &dyn Fn(&str) -> Poly,
) -> Poly {
    let mut sum = ring.zero();
    let mut sign = 1;
    while *at < tokens.len() && tokens[*at] != ")" {
        if tokens[*at] == "+" || tokens[*at] == "-" {
            sign = if tokens[*at] == "-" { -1 } else { 1 };
            *at += 1;
        }
        let term = product_of_powers(ring, tokens, at, atom);
        sum = if sign < 0 { ring.sub(&sum, &term) } else { ring.add(&sum, &term) };
    }
    sum
}

/// A product of powers, read from `tokens` at `at`.
fn product_of_powers(
    ring: &MPolyRing<Integers>,
    tokens: &[String],
    at: &mut usize,
    atom: &dyn Fn(&str) -> Poly,
) -> Poly {
    let mut product = ring.one();
    loop {
        let base = if tokens[*at] == "(" {
            *at += 1;
            let inner = expression(ring, tokens, at, atom);
            *at += 1;
            inner
        } else {
            *at += 1;
            atom(&tokens[*at - 1])
        };
        let power = if tokens.get(*at).is_some_and(|t| t == "^") {
            *at += 2;
            tokens[*at - 1].parse().unwrap()
        } else {
            1
        };
        product = ring.mul(&product, &ring.power(&base, power));
        if tokens.get(*at).is_none_or(|t| t != "*") {
            return product;
        }
        *at += 1;
    }
}

/// The square-free parts are the products of the factors with the same exponent.
#[test]
fn square_free_parts() {
    for seed in 0..40 {
        let mut random = Random::new(100 + seed);
        let count = 2 + seed as usize % 2;
        let ring = MPolyRing::new(ZZ, names(count), ORDERS[seed as usize % 3]).unwrap();
        let mut f = ring.integer(&(-6).into());
        for exponent in 1..=3 {
            f = ring.mul(&f, &ring.power(&piece(&ring, &mut random, &vec![2; count]), exponent));
        }
        let parts = ring.square_free(&f, &NONE).unwrap();
        let found = ring.factor(&f, &NONE).unwrap();
        assert_eq!(parts.unit, found.unit);
        assert!(parts.factors == by_exponent(&ring, &found), "seed {seed}");
    }
}

/// The products of the factors with the same exponent, from the lowest exponent on.
fn by_exponent(ring: &MPolyRing<Integers>, found: &Factorization<Integer>) -> Vec<(Poly, usize)> {
    let mut parts: Vec<(Poly, usize)> = Vec::new();
    for (g, e) in &found.factors {
        match parts.iter_mut().find(|(_, k)| k == e) {
            Some((part, _)) => *part = ring.mul(part, g),
            None => parts.push((g.clone(), *e)),
        }
    }
    parts.sort_by_key(|(_, e)| *e);
    parts
}

/// Over the fractions the factors have integers as coefficients, and the square-free parts have 1 as
/// their highest coefficient, as in SymPy.
#[test]
fn over_the_fractions() {
    let ring = MPolyRing::new(QQ, ["a", "b"], Order::Lex).unwrap();
    let [a, b] = [ring.generator(0).unwrap(), ring.generator(1).unwrap()];
    let fraction = |n: i64, d: i64| ring.constant(Fraction::new(n, d).unwrap());
    let sum = ring.add(&ring.mul(&fraction(1, 2), &a), &ring.mul(&fraction(1, 3), &b));
    let f = ring.mul(&fraction(5, 7), &ring.mul(&ring.power(&sum, 2), &ring.sub(&a, &b)));
    let found = ring.factor(&f, &NONE).unwrap();
    assert_eq!(texts(&ring, &found), [("a - b".into(), 1), ("3*a + 2*b".into(), 2)]);
    assert_eq!(found.unit, Fraction::new(5, 252).unwrap());
    let parts = ring.square_free(&f, &NONE).unwrap();
    assert_eq!(texts(&ring, &parts), [("a - b".into(), 1), ("a + 2*b/3".into(), 2)]);
    assert_eq!(parts.unit, Fraction::new(5, 28).unwrap());
}

/// The factors as texts, with their exponents.
fn texts(ring: &MPolyRing<Rationals>, found: &Factorization<Fraction>) -> Vec<(String, usize)> {
    found.factors.iter().map(|(g, e)| (ring.text(g), *e)).collect()
}

/// Numbers have no factors, and 0 has the unit 0.
#[test]
fn numbers() {
    let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Grevlex).unwrap();
    for n in [0, 1, -1, 12, -12] {
        let f = ring.integer(&n.into());
        for found in [ring.factor(&f, &NONE).unwrap(), ring.square_free(&f, &NONE).unwrap()] {
            assert_eq!((found.unit, found.factors.len()), (Integer::from(n), 0));
        }
    }
}

/// Three factors with 16 terms each in three variables, as in the benchmark.
#[test]
fn three_sparse_factors() {
    let ring = MPolyRing::new(ZZ, ["x", "y", "z"], Order::Lex).unwrap();
    let mut random = Random::new(7);
    let pieces: Vec<_> = (0..3)
        .map(|_| {
            let f = random_poly(&ring, &mut random, 15, &[5, 5, 5], 1);
            ring.add(&f, &ring.one())
        })
        .collect();
    let f = pieces.iter().fold(ring.one(), |all, g| ring.mul(&all, g));
    let found = ring.factor(&f, &NONE).unwrap();
    check(&ring, &f, &found);
    assert_eq!(found.factors.len(), 3);
}

/// The shifts up to a bound for which both polynomials have a common factor with the first variable.
fn slow_shifts(ring: &MPolyRing<Integers>, f: &Poly, g: &Poly, bound: i64) -> BTreeSet<Integer> {
    let has_common = |a: &Integer| {
        let mut values: Vec<_> = (0..2).map(|i| ring.generator(i).unwrap()).collect();
        values[0] = ring.add(&values[0], &ring.integer(a));
        let shifted = ring.compose(g, ring, &values, &NONE).unwrap();
        let common = ring.gcd(f, &shifted, &NONE).unwrap();
        ring.degrees(&common).is_some_and(|degrees| degrees[0] > 0)
    };
    (0..=bound).map(Integer::from).filter(has_common).collect()
}

/// Two products whose factors are one polynomial shifted by up to 8, and another one.
fn shifted_products(ring: &MPolyRing<Integers>, random: &mut Random) -> [Poly; 2] {
    let part = piece(ring, random, &[2, 1]);
    let mut product = [ring.integer(&2.into()), piece(ring, random, &[1, 1])];
    let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    for _ in 0..4 {
        let shift = ring.integer(&Integer::from(random.below(9)));
        let shifted = ring.compose(&part, ring, &[ring.add(&x, &shift), y.clone()], &NONE);
        let side = &mut product[random.below(2)];
        *side = ring.mul(side, &shifted.unwrap());
    }
    product
}

#[test]
fn shifts_between_factors() {
    let ring = MPolyRing::new(ZZ, names(2), Order::Lex).unwrap();
    let mut random = Random::new(41);
    let mut found = 0;
    for _ in 0..40 {
        let [f, g] = shifted_products(&ring, &mut random);
        let shifts = ring.dispersions(&f, &g, 0, &NONE).unwrap();
        if [&f, &g].iter().all(|f| ring.degrees(f).unwrap()[0] > 0) {
            // Between factors that weren't made of one polynomial there is hardly ever a shift.
            assert_eq!(shifts, slow_shifts(&ring, &f, &g, 30));
            found += shifts.iter().filter(|a| !a.is_zero()).count();
        }
    }
    assert!(found > 20, "{found}");
    let zero = BTreeSet::from([Integer::ZERO]);
    assert_eq!(ring.dispersions(&ring.one(), &ring.generator(0).unwrap(), 0, &NONE), Ok(zero));
    // For x^2 + 7 the two highest coefficients ask for a shift by 1, but that gives x^2 + 2*x + 8.
    let square = |b: i64, c: i64| {
        ring.from_terms([([2, 0], 1.into()), ([1, 0], b.into()), ([0, 0], c.into())]).unwrap()
    };
    let shifts = |c| ring.dispersions(&square(2, c), &square(0, 7), 0, &NONE).unwrap();
    assert_eq!((shifts(5), shifts(8)), (BTreeSet::new(), BTreeSet::from([Integer::ONE])));
}

/// Work that takes long or needs much memory stops when the limits say so, and a dense form that is too
/// large is refused by name.
#[test]
fn limits() {
    let ring = MPolyRing::new(ZZ, names(3), Order::Lex).unwrap();
    let mut random = Random::new(3);
    let pieces: Vec<_> =
        (0..3).map(|_| random_poly(&ring, &mut random, 30, &[8, 8, 8], 2)).collect();
    let f = pieces.iter().fold(ring.one(), |all, g| ring.mul(&all, g));
    let limits = Limits::none().with_seconds(0.02).unwrap();
    assert_eq!(ring.factor(&f, &limits).map(|_| ()), Err(Error::Stopped(Stop::Time)));
    let x = |i: usize| ring.generator(i).unwrap();
    let wide = ring.add(
        &ring.mul(&ring.power(&x(0), 600), &ring.power(&ring.mul(&x(1), &x(2)), 600)),
        &ring.add(&x(0), &x(1)),
    );
    let wide = ring.mul(&wide, &ring.add(&ring.mul(&x(0), &x(1)), &x(2)));
    assert!(matches!(ring.factor(&wide, &NONE), Err(Error::Unsupported(_))));
}
