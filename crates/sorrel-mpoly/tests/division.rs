//! Division, checked with products and against the way that the books describe.

mod common;

use common::{NONE, ORDERS, check_form, names, random_poly};
use sorrel_base::{Error, Random, Stop};
use sorrel_finite::SmallField;
use sorrel_int::Integer;
use sorrel_mpoly::{MPoly, MPolyRing, Multivariate, Order};
use sorrel_poly::PolyRing;
use sorrel_ring::{LongPrimeField, PrimeField, QQ, ResiduesModN, Ring, ZZ};

/// The highest term alone.
fn highest<R: Ring>(ring: &MPolyRing<R>, f: &MPoly<R::Element>) -> MPoly<R::Element> {
    ring.from_terms(ring.terms(f).take(1).map(|(e, c)| (e, c.clone()))).unwrap()
}

/// The quotient of two terms, if there is one.
fn quotient_of_terms<R: Ring>(
    ring: &MPolyRing<R>,
    a: &MPoly<R::Element>,
    b: &MPoly<R::Element>,
) -> Option<MPoly<R::Element>> {
    let ((e, c), (d, b)) = (ring.terms(a).next()?, ring.terms(b).next()?);
    let exponents = e.iter().zip(&d).map(|(e, d)| e.checked_sub(*d)).collect::<Option<Vec<_>>>()?;
    let coefficient = ring.base().divide(c, b).ok()?;
    ring.from_terms([(exponents, coefficient)]).ok()
}

/// Division as Cox, Little and O'Shea describe it in "Ideals, Varieties, and Algorithms".
fn by_the_book<R: Multivariate>(
    ring: &MPolyRing<R>,
    f: &MPoly<R::Element>,
    divisors: &[MPoly<R::Element>],
) -> (Vec<MPoly<R::Element>>, MPoly<R::Element>) {
    let (mut quotients, mut rest) = (vec![ring.zero(); divisors.len()], ring.zero());
    let mut left = f.clone();
    while !left.is_empty() {
        let top = highest(ring, &left);
        let divide = |g| quotient_of_terms(ring, &top, &highest(ring, g));
        let found = divisors.iter().map(divide).enumerate().find_map(|(i, q)| Some((i, q?)));
        if let Some((i, quotient)) = found {
            left = ring.sub(&left, &ring.mul(&quotient, &divisors[i]));
            quotients[i] = ring.add(&quotients[i], &quotient);
        } else {
            left = ring.sub(&left, &top);
            rest = ring.add(&rest, &top);
        }
    }
    (quotients, rest)
}

fn check_exact<R: Multivariate>(ring: &MPolyRing<R>, f: &MPoly<R::Element>, g: &MPoly<R::Element>) {
    let product = ring.mul(f, g);
    let quotient = ring.divide_exactly(&product, g, &NONE).unwrap();
    check_form(ring, &quotient);
    assert!(quotient == *f, "{:?} {} by {}", ring.order(), product.len(), g.len());
    // One coefficient more, and there is almost never a quotient.
    for i in 0..product.len().min(9) {
        let mut terms: Vec<_> = ring.terms(&product).map(|(e, c)| (e, c.clone())).collect();
        let place = i * 5 % terms.len();
        terms[place].1 = ring.base().add(&terms[place].1, &ring.base().one());
        let other = ring.from_terms(terms).unwrap();
        match ring.divide_exactly(&other, g, &NONE) {
            Ok(quotient) => assert!(ring.mul(&quotient, g) == other),
            Err(error) => assert!(matches!(error, Error::NotInvertible(_))),
        }
    }
}

/// Exact division over a domain, for polynomials that are full, thin, and long.
fn check_domain<R: Multivariate>(base: R, digits: usize) {
    let mut random = Random::new(5);
    let shapes: [(&[usize], usize, usize); 8] = [
        (&[5], 3, 4),
        (&[90], 60, 70),
        (&[3, 3, 3], 40, 50),
        (&[3, 3, 3], 40, 1),
        (&[20, 1, 20], 1, 30),
        (&[30, 30, 30, 30], 20, 30),
        (&[40; 12], 20, 20),
        (&[20; 40], 5, 6),
    ];
    for order in ORDERS {
        for (largest, m, n) in shapes {
            let ring = MPolyRing::new(base.clone(), names(largest.len()), order).unwrap();
            let [f, g] = [m, n].map(|n| random_poly(&ring, &mut random, n, largest, digits));
            check_exact(&ring, &f, if g.is_empty() { &f } else { &g });
        }
    }
}

#[test]
fn exact_division() {
    check_domain(ZZ, 1);
    check_domain(ZZ, 3);
    check_domain(QQ, 1);
    check_domain(PrimeField::new(7).unwrap(), 1);
    check_domain(PrimeField::new(u64::MAX - 58).unwrap(), 2);
    check_domain(SmallField::new(3, 2, "a", &NONE).unwrap(), 1);
    check_domain(LongPrimeField::trusting(Integer::from(2).power(127) - 1).unwrap(), 2);
}

/// The divisor's highest coefficient is 1, so there is always a quotient although some products are zero.
#[test]
fn exact_division_with_zero_divisors() {
    let mut random = Random::new(6);
    for order in ORDERS {
        let ring = MPolyRing::new(ResiduesModN::new(12).unwrap(), names(3), order).unwrap();
        for count in [2, 9, 30] {
            let [f, g] = [count, 7].map(|n| random_poly(&ring, &mut random, n, &[3, 3, 3], 1));
            let top = ring.from_terms([([4, 4, 4], 1)]).unwrap();
            check_exact(&ring, &f, &ring.add(&g, &top));
        }
    }
    // The square of x + 2*y has no y modulo 4, but the quotient has one.
    let ring = MPolyRing::new(ResiduesModN::new(4).unwrap(), ["x", "y"], Order::Lex).unwrap();
    let f = ring.from_terms([([1, 0], 1), ([0, 1], 2)]).unwrap();
    assert_eq!(ring.text(&ring.mul(&f, &f)), "x**2");
    check_exact(&ring, &f, &f);
}

/// Coefficients of all lengths around the places where the array has to give up.
#[test]
fn exact_division_of_long_numbers() {
    let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    let mut random = Random::new(7);
    for (bits_f, bits_g) in [(40, 40), (61, 62), (62, 62), (63, 50), (64, 30), (100, 10), (20, 90)]
    {
        let mut all = |bits: usize| {
            let number = |c: i64| (&Integer::from(1) << bits) - c;
            let terms = (0..9).map(|i| ([i % 3, i / 3], number(random.below(3) as i64)));
            ring.from_terms(terms.collect::<Vec<_>>()).unwrap()
        };
        let (f, g) = (all(bits_f), all(bits_g));
        check_exact(&ring, &f, &g);
        check_exact(&ring, &ring.negate(&f), &g);
        check_exact(&ring, &f, &ring.negate(&g));
    }
}

#[test]
fn remainders() {
    fn check<R: Multivariate>(base: R) {
        let mut random = Random::new(8);
        for (order, count) in ORDERS.into_iter().flat_map(|order| [1, 2, 3].map(|n| (order, n))) {
            let ring = MPolyRing::new(base.clone(), names(3), order).unwrap();
            let f = random_poly(&ring, &mut random, 12, &[5, 4, 3], 1);
            let divisor = |_| random_poly(&ring, &mut random, 4, &[2, 2, 2], 1);
            let mut divisors: Vec<_> = (0..count).map(divisor).collect();
            divisors.retain(|g| !g.is_empty());
            let (quotients, rest) = ring.div_rem_by_all(&f, &divisors, &NONE).unwrap();
            quotients.iter().chain([&rest]).for_each(|f| check_form(&ring, f));
            assert!((quotients, rest) == by_the_book(&ring, &f, &divisors), "{base:?} {order:?}");
        }
    }
    check(ZZ);
    check(QQ);
    check(PrimeField::new(5).unwrap());
    check(ResiduesModN::new(12).unwrap());
    check(PolyRing::new(PrimeField::new(3).unwrap(), "t"));
}

/// Replacing x by a high power of y gives exponents that need wider fields than both polynomials.
#[test]
fn remainders_with_large_exponents() {
    let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    let term = |x, y| ring.from_terms([([x, y], Integer::ONE)]).unwrap();
    for power in [3, 1 << 20, 1 << 30, 1 << 58] {
        let divisor = ring.sub(&term(1, 0), &term(0, power));
        let (quotient, rest) = ring.div_rem(&term(8, 1), &divisor, &NONE).unwrap();
        assert_eq!(ring.text(&rest), format!("y**{}", 8 * power + 1));
        assert!(ring.add(&ring.mul(&quotient, &divisor), &rest) == term(8, 1));
    }
    let divisor = ring.sub(&term(1, 0), &term(0, 1 << 60));
    let too_large = Error::Unsupported("exponents from 2^63 on".into());
    assert_eq!(ring.div_rem(&term(8, 1), &divisor, &NONE), Err(too_large));
}

/// Without a look at the exponents, these quotients would have a million terms before they fail.
#[test]
fn quotients_that_do_not_exist() {
    let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    let term = |x, y| ring.from_terms([([x, y], Integer::ONE)]).unwrap();
    let started = std::time::Instant::now();
    for (a, b) in [
        (term(1 << 40, 0), ring.sub(&term(1, 0), &term(0, 1))),
        (ring.add(&term(1 << 40, 0), &term(0, 9)), ring.sub(&term(1, 0), &term(0, 1))),
        (ring.add(&term(1, 1), &ring.one()), ring.add(&term(1, 0), &term(0, 2))),
    ] {
        assert!(matches!(ring.divide_exactly(&a, &b, &NONE), Err(Error::NotInvertible(_))));
    }
    assert!(started.elapsed().as_secs_f64() < 0.1);
}

/// The coefficients in one variable, from the constant one on.
fn dense<R: Multivariate>(
    ring: &MPolyRing<R>,
    f: &MPoly<R::Element>,
    i: usize,
) -> Vec<MPoly<R::Element>> {
    let mut list = Vec::new();
    for (e, c) in ring.coefficients_in(f, i).unwrap() {
        list.resize(list.len().max(e as usize + 1), ring.zero());
        list[e as usize] = c;
    }
    list
}

/// Division in one variable against that of lists whose entries are the polynomials in the others.
fn check_in_one_variable<R: Multivariate>(
    ring: &MPolyRing<R>,
    [a, b]: [&MPoly<R::Element>; 2],
    i: usize,
) {
    let lists = PolyRing::new(ring.clone(), "x");
    let [of_a, of_b] = [a, b].map(|f| dense(ring, f, i));
    let (quotient, rest) = ring.div_rem_partly(a, b, i, &NONE).unwrap();
    let slow = lists.div_rem_partly(&of_a, &of_b, &NONE).unwrap();
    assert!((dense(ring, &quotient, i), dense(ring, &rest, i)) == slow);
    [quotient, rest].iter().for_each(|f| check_form(ring, f));

    let (quotient, rest) = ring.pseudo_div_rem(a, b, i, &NONE).unwrap();
    let slow = lists.pseudo_div_rem(&of_a, &of_b, &NONE).unwrap();
    assert!((dense(ring, &quotient, i), dense(ring, &rest, i)) == slow);
    let steps = (of_a.len() + 1).saturating_sub(of_b.len());
    let scaled = ring.mul(a, &ring.power(&of_b[of_b.len() - 1], steps as u64));
    assert!(ring.add(&ring.mul(&quotient, b), &rest) == scaled);
}

fn check_all_variables<R: Multivariate>(base: &R) {
    let mut random = Random::new(23);
    for round in 0..60 {
        let ring = MPolyRing::new(base.clone(), names(1 + round % 3), ORDERS[round % 2]).unwrap();
        let largest = &[3, 2, 1][..ring.variables().len()];
        let [b, c, rest] =
            [3, 3, 2].map(|count| random_poly(&ring, &mut random, count, largest, 1));
        // A multiple of the divisor, so that some coefficients can be divided, and something small.
        let a = ring.add(&ring.mul(&b, &c), &rest);
        for i in (0..largest.len()).filter(|_| !b.is_empty()) {
            check_in_one_variable(&ring, [&a, &b], i);
            check_in_one_variable(&ring, [&rest, &b], i);
        }
    }
}

#[test]
fn division_in_one_variable() {
    check_all_variables(&ZZ);
    check_all_variables(&QQ);
    check_all_variables(&PrimeField::new(3).unwrap());
    let ring = MPolyRing::new(ZZ, names(2), Order::Lex).unwrap();
    let error = ring.div_rem_partly(&ring.one(), &ring.zero(), 0, &NONE);
    assert_eq!(error, Err(Error::DivisionByZero));
    let error = ring.pseudo_div_rem(&ring.one(), &ring.zero(), 0, &NONE);
    assert_eq!(error, Err(Error::DivisionByZero));
    assert!(matches!(
        ring.div_rem_partly(&ring.one(), &ring.one(), 2, &NONE),
        Err(Error::Invalid(_))
    ));
}

#[test]
fn division_by_zero_and_limits() {
    let ring = MPolyRing::new(ZZ, names(4), Order::Lex).unwrap();
    let mut random = Random::new(9);
    let f = random_poly(&ring, &mut random, 900, &[40; 4], 1);
    assert_eq!(ring.divide_exactly(&f, &ring.zero(), &NONE), Err(Error::DivisionByZero));
    assert_eq!(ring.divide_exactly(&ring.zero(), &ring.zero(), &NONE), Err(Error::DivisionByZero));
    assert_eq!(ring.div_rem(&f, &ring.zero(), &NONE), Err(Error::DivisionByZero));
    assert_eq!(ring.div_rem_by_all(&f, &[], &NONE), Ok((vec![], f.clone())));
    let product = ring.mul(&f, &f);
    let limits = NONE.with_seconds(0.02).unwrap();
    assert_eq!(ring.divide_exactly(&product, &f, &limits), Err(Error::Stopped(Stop::Time)));
}
