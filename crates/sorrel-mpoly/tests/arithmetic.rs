//! Sums, products and powers, each compared with its definition.

use sorrel_base::{Error, Limits, Random, Stop};
use sorrel_finite::SmallField;
use sorrel_int::Integer;
use sorrel_mpoly::{MPoly, MPolyRing, Multivariate, Order};
use sorrel_poly::PolyRing;
use sorrel_ring::{LongPrimeField, PrimeField, QQ, ResiduesModN, Ring, ZZ, laws};
use std::cmp::{Ordering, Reverse};
use std::collections::BTreeMap;

const NONE: Limits = Limits::none();
const ORDERS: [Order; 3] = [Order::Lex, Order::Grlex, Order::Grevlex];

/// A polynomial as a table of its terms.
type Table<E> = BTreeMap<Vec<u64>, E>;

/// Names for so many variables.
fn names(count: usize) -> Vec<String> {
    (0..count).map(|i| format!("x{i}")).collect()
}

/// An integer with one digit, or sometimes a longer one.
fn integer(random: &mut Random, digits: usize) -> Integer {
    let mut digits = random.digits(1 + random.clone().below(digits), 0);
    let last = digits.len() - 1;
    digits[last] >>= 1 + random.below(63);
    Integer::from_digits(random.below(2) == 0, &digits)
}

/// A polynomial with random exponents up to these.
fn random_poly<R: Ring>(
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

fn table<R: Ring>(ring: &MPolyRing<R>, f: &MPoly<R::Element>) -> Table<R::Element> {
    ring.terms(f).map(|(exponents, c)| (exponents, c.clone())).collect()
}

/// The definition of the orders, as it is in the books.
fn compare(order: Order, a: &[u64], b: &[u64]) -> Ordering {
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
fn check_form<R: Ring>(ring: &MPolyRing<R>, f: &MPoly<R::Element>) {
    let terms: Vec<_> = ring.terms(f).collect();
    assert!(terms.is_sorted_by(|a, b| compare(ring.order(), &a.0, &b.0).is_gt()));
    assert!(terms.iter().all(|(_, c)| !ring.base().is_zero(c)));
    let again = ring.from_terms(terms.into_iter().map(|(e, c)| (e, c.clone())));
    assert!(again.unwrap() == *f, "not the narrowest packing");
}

fn add_term<R: Ring>(base: &R, sum: &mut Table<R::Element>, exponents: Vec<u64>, c: &R::Element) {
    let entry = sum.entry(exponents).or_insert_with(|| base.zero());
    base.add_to(entry, c);
}

/// A sum, a difference and a product by their definitions.
fn by_definition<R: Multivariate>(
    ring: &MPolyRing<R>,
    f: &MPoly<R::Element>,
    g: &MPoly<R::Element>,
) -> [Table<R::Element>; 3] {
    let base = ring.base();
    let (mut sum, mut difference, mut product) = (table(ring, f), table(ring, f), Table::new());
    for (e, c) in ring.terms(g) {
        add_term(base, &mut sum, e.clone(), c);
        add_term(base, &mut difference, e.clone(), &base.negate(c));
        for (d, b) in ring.terms(f) {
            let exponents = d.iter().zip(&e).map(|(d, e)| d + e).collect();
            add_term(base, &mut product, exponents, &base.mul(b, c));
        }
    }
    [sum, difference, product].map(|mut table| {
        table.retain(|_, c| !base.is_zero(c));
        table
    })
}

fn check_pair<R: Multivariate>(ring: &MPolyRing<R>, f: &MPoly<R::Element>, g: &MPoly<R::Element>) {
    let answers = [ring.add(f, g), ring.sub(f, g), ring.mul(f, g)];
    assert!(ring.mul(g, f) == answers[2]);
    for (expected, answer) in by_definition(ring, f, g).iter().zip(&answers) {
        check_form(ring, answer);
        assert!(table(ring, answer) == *expected, "{:?} {} {}", ring.order(), f.len(), g.len());
    }
}

fn check_ring<R: Multivariate>(base: R, digits: usize) {
    let mut random = Random::new(1);
    let mut many = vec![1; 40];
    many[3] = 20;
    // Full boxes, thin ones, and exponents that need one word, two, and more than two.
    let shapes: [(&[usize], usize, usize); 9] = [
        (&[3], 4, 3),
        (&[400], 2000, 2000),
        (&[3, 3, 3], 30, 50),
        (&[30, 30, 30, 30], 1, 40),
        (&[30, 30, 30, 30], 60, 90),
        (&[1, 1, 1, 1000, 1, 1, 1, 1, 1, 1], 40, 50),
        (&[40; 12], 30, 40),
        (&[20; 40], 12, 15),
        (&many, 20, 20),
    ];
    for order in ORDERS {
        for (largest, m, n) in shapes {
            let ring = MPolyRing::new(base.clone(), names(largest.len()), order).unwrap();
            let f = random_poly(&ring, &mut random, m, largest, digits);
            let g = random_poly(&ring, &mut random, n, largest, digits);
            check_pair(&ring, &f, &g);
            check_pair(&ring, &f, &ring.add(&f, &ring.one()));
        }
    }
}

#[test]
fn sums_and_products() {
    check_ring(ZZ, 1);
    check_ring(ZZ, 3);
    check_ring(QQ, 1);
    check_ring(PrimeField::new(7).unwrap(), 1);
    check_ring(PrimeField::new(u64::MAX - 58).unwrap(), 2);
    check_ring(ResiduesModN::new(12).unwrap(), 1);
}

#[test]
fn sums_and_products_over_other_rings() {
    check_ring(SmallField::new(3, 2, "a", &NONE).unwrap(), 1);
    check_ring(LongPrimeField::trusting(Integer::from(2).power(127) - 1).unwrap(), 2);
    check_ring(PolyRing::new(ZZ, "t"), 1);
}

/// Words that are as large as possible, with both signs, so that sums get as long as they can.
#[test]
fn the_largest_words() {
    let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    let all_equal = |count: u64, c: Integer| {
        ring.from_terms((0..count).map(|i| ([i / 10, i % 10], c.clone()))).unwrap()
    };
    for (count, size) in [(9, i64::MAX), (9, i64::MIN), (300, i64::MIN), (300, 1 << 58)] {
        let f = all_equal(count, size.into());
        for sign in [1, -1] {
            let g = all_equal(count, Integer::from(size) * sign);
            check_pair(&ring, &f, &g);
            check_pair(&ring, &ring.negate(&f), &g);
        }
    }
}

#[test]
fn laws_of_a_ring() {
    fn check<R: Multivariate>(base: R) {
        let mut random = Random::new(2);
        for order in ORDERS {
            let ring = MPolyRing::new(base.clone(), ["x", "y", "z"], order).unwrap();
            let mut list = vec![ring.zero(), ring.one(), ring.integer(&2.into())];
            list.extend((0..2).map(|i| ring.generator(i).unwrap()));
            list.extend([2, 5].map(|n| random_poly(&ring, &mut random, n, &[2, 1, 2], 1)));
            assert_eq!(laws::check(&ring, &list), Ok(()), "{base:?} {order:?}");
        }
    }
    check(ZZ);
    check(QQ);
    check(PrimeField::new(2).unwrap());
    check(PrimeField::new(1_073_741_789).unwrap());
    check(ResiduesModN::new(12).unwrap());
    check(ResiduesModN::new(1).unwrap());
    check(PolyRing::new(ZZ, "t"));
    check(MPolyRing::new(ZZ, ["t", "u"], Order::Grevlex).unwrap());
}

/// Without variables, the polynomials are the elements of the base.
#[test]
fn no_variables() {
    let ring = MPolyRing::new(PrimeField::new(7).unwrap(), names(0), Order::Grevlex).unwrap();
    let list: Vec<_> = (0..7).map(|c| ring.constant(c)).collect();
    assert_eq!(laws::check(&ring, &list), Ok(()));
    assert_eq!(ring.size(), Integer::from(7));
    assert_eq!(ring.text(&list[3]), "3");
    assert_eq!(ring.terms(&list[3]).collect::<Vec<_>>(), [(vec![], &3)]);
}

/// Powers by both methods, against products one after the other.
#[test]
fn powers() {
    fn check<R: Multivariate>(base: R) {
        let mut random = Random::new(3);
        let shapes: [(&[usize], usize, u64); 6] = [
            (&[50], 2, 40),
            (&[1, 1, 1], 4, 12),
            (&[3], 4, 25),
            (&[4, 4], 12, 5),
            (&[30; 8], 3, 9),
            (&[9, 9, 9], 1, 7),
        ];
        for (order, (largest, count, exponent)) in ORDERS.into_iter().cycle().zip(shapes) {
            let ring = MPolyRing::new(base.clone(), names(largest.len()), order).unwrap();
            let f = random_poly(&ring, &mut random, count, largest, 1);
            let power = (0..exponent).fold(ring.one(), |power, _| ring.mul(&power, &f));
            let answer = ring.power(&f, exponent);
            check_form(&ring, &answer);
            assert!(answer == power, "{base:?} {largest:?} {count} {exponent}");
        }
    }
    check(ZZ);
    check(QQ);
    check(PrimeField::new(5).unwrap());
    check(ResiduesModN::new(1 << 20).unwrap());
    check(PolyRing::new(ZZ, "t"));
}

#[test]
fn large_exponents() {
    let too_large = Error::Unsupported("exponents from 2^63 on".into());
    for order in ORDERS {
        let ring = MPolyRing::new(ZZ, ["x", "y"], order).unwrap();
        let term = |x: u64, y: u64| ring.from_terms([([x, y], Integer::ONE)]);
        assert_eq!(term(1 << 63, 0), Err(too_large.clone()));
        assert_eq!(term(u64::MAX, u64::MAX), Err(too_large.clone()));
        assert_eq!(term(1 << 62, 1 << 62), Err(too_large.clone()));
        let [x, y] = [term(1 << 62, 0).unwrap(), term(0, 1 << 62).unwrap()];
        let sum = ring.add(&ring.add(&x, &y), &ring.one());
        for f in [&x, &sum] {
            assert_eq!(ring.multiply(f, &x, &NONE), Err(too_large.clone()));
            assert_eq!(ring.multiply(f, &y, &NONE), Err(too_large.clone()));
            assert_eq!(ring.power_within(f, 2, &NONE), Err(too_large.clone()));
            assert_eq!(ring.power_within(f, u64::MAX, &NONE), Err(too_large.clone()));
        }
        check_pair(&ring, &sum, &term((1 << 61) - 1, 1 << 60).unwrap());
        check_pair(&ring, &sum, &ring.add(&ring.one(), &term(1, 1).unwrap()));
    }
}

#[test]
fn text() {
    let ring = MPolyRing::new(QQ, ["x", "y"], Order::Lex).unwrap();
    let half = QQ.divide(&QQ.one(), &QQ.integer(&2.into())).unwrap();
    let terms = [([2, 1], QQ.one()), ([0, 1], half.clone()), ([0, 0], -half)];
    let f = ring.from_terms(terms).unwrap();
    assert_eq!(ring.text(&f), "x**2*y + y/2 - 1/2");
    let over = MPolyRing::new(PolyRing::new(ZZ, "t"), ["x"], Order::Lex).unwrap();
    let t = over.base().generator();
    let f = over.from_terms([([3], over.base().add(&t, &over.base().one())), ([0], t)]).unwrap();
    assert_eq!(over.text(&f), "(t + 1)*x**3 + t");
    assert_eq!(over.text(&over.zero()), "0");
}

#[test]
fn wrong_arguments() {
    assert!(MPolyRing::new(ZZ, ["x", "y", "x"], Order::Lex).is_err());
    let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    assert!(ring.generator(2).is_err());
    for wrong in [vec![], vec![1], vec![1, 2, 3]] {
        assert!(ring.from_terms([(wrong, Integer::ONE)]).is_err());
    }
}

#[test]
fn limits_stop_the_work() {
    let ring = MPolyRing::new(ZZ, names(5), Order::Lex).unwrap();
    let mut random = Random::new(4);
    let f = random_poly(&ring, &mut random, 3000, &[60; 5], 1);
    let stopped = |limits: Limits, stop| {
        let started = std::time::Instant::now();
        assert_eq!(ring.multiply(&f, &f, &limits), Err(Error::Stopped(stop)));
        assert!(started.elapsed().as_secs_f64() < 0.5);
    };
    stopped(NONE.with_seconds(0.05).unwrap(), Stop::Time);
    stopped(NONE.with_bytes(1 << 20), Stop::Memory);
    let sum = (0..5).fold(ring.one(), |sum, i| ring.add(&sum, &ring.generator(i).unwrap()));
    let limits = NONE.with_bytes(1 << 20);
    assert_eq!(ring.power_within(&sum, 60, &limits), Err(Error::Stopped(Stop::Memory)));
}
