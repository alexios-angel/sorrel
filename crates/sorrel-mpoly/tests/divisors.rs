//! Greatest common divisors, checked with products and against the way of the textbooks.

mod common;

use common::{NONE, ORDERS, check_form, integer, names, random_poly};
use sorrel_base::{Error, Limits, Random, Stop};
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_int::{Fraction, Integer};
use sorrel_mpoly::{Divisors, MPoly, MPolyRing, Order};
use sorrel_ring::{LongPrimeField, PrimeField, QQ, Ring, ZZ};

/// The degree in a variable, and the coefficient of its highest power.
fn top<R: Divisors>(
    ring: &MPolyRing<R>,
    f: &MPoly<R::Element>,
    x: usize,
) -> (u64, MPoly<R::Element>) {
    ring.coefficients_in(f, x).unwrap().swap_remove(0)
}

/// The content with respect to a variable, and the rest.
fn split<R: Divisors>(
    ring: &MPolyRing<R>,
    f: &MPoly<R::Element>,
    x: usize,
) -> [MPoly<R::Element>; 2] {
    let parts = ring.coefficients_in(f, x).unwrap();
    let content = parts.iter().fold(ring.zero(), |sum, (_, part)| by_the_book(ring, &sum, part));
    let rest = ring.divide(f, &content).unwrap();
    [content, rest]
}

/// What is left of a after a division by b, where a may be multiplied with a polynomial without x.
fn remainder<R: Divisors>(
    ring: &MPolyRing<R>,
    mut a: MPoly<R::Element>,
    b: &MPoly<R::Element>,
    x: usize,
) -> MPoly<R::Element> {
    let (degree, highest) = top(ring, b, x);
    while !a.is_empty() && top(ring, &a, x).0 >= degree {
        let (e, c) = top(ring, &a, x);
        let step = ring.mul(&c, &ring.power(&ring.generator(x).unwrap(), e - degree));
        a = ring.sub(&ring.mul(&a, &highest), &ring.mul(&step, b));
    }
    a
}

/// Euclid's algorithm in the first variable, whose coefficients are polynomials in the others. After each
/// step the content is taken out (Knuth, "The Art of Computer Programming", volume 2, algorithm 4.6.1E).
fn by_the_book<R: Divisors>(
    ring: &MPolyRing<R>,
    a: &MPoly<R::Element>,
    b: &MPoly<R::Element>,
) -> MPoly<R::Element> {
    let has = |f, k: usize| ring.degrees(f).is_some_and(|degrees| degrees[k] > 0);
    let first = (0..ring.variables().len()).find(|&k| has(a, k) || has(b, k));
    let Some(x) = first.filter(|_| !a.is_empty() && !b.is_empty()) else {
        // Only numbers are left, or one of both is 0.
        return ring.gcd(a, b, &NONE).unwrap();
    };
    let ([content_a, mut a], [content_b, mut b]) = (split(ring, a, x), split(ring, b, x));
    while !b.is_empty() {
        let rest = remainder(ring, a, &b, x);
        a = b;
        b = if rest.is_empty() { rest } else { split(ring, &rest, x)[1].clone() };
    }
    let common = ring.mul(&by_the_book(ring, &content_a, &content_b), &a);
    ring.gcd(&common, &common, &NONE).unwrap()
}

/// Multiplies two polynomials with a third one and gets it back.
fn check<R: Divisors>(ring: &MPolyRing<R>, [g, a, b]: &[MPoly<R::Element>; 3], is_small: bool) {
    let (f, h) = (ring.mul(g, a), ring.mul(g, b));
    let [common, left, right] = ring.cofactors(&f, &h, &NONE).unwrap();
    check_form(ring, &common);
    // The highest coefficient is the one that the ring prefers.
    assert!(common.is_empty() || ring.gcd(&common, &common, &NONE) == Ok(common.clone()));
    assert!(ring.mul(&common, &left) == f && ring.mul(&common, &right) == h);
    assert!(ring.gcd(&h, &f, &NONE) == Ok(common.clone()));
    if !common.is_empty() {
        assert!(ring.divide(&common, g).is_ok(), "{} and {}", ring.text(&f), ring.text(&h));
        assert!(ring.gcd(&left, &right, &NONE) == Ok(ring.one()));
    }
    if is_small {
        assert!(common == by_the_book(ring, &f, &h), "{} and {}", ring.text(&f), ring.text(&h));
    }
    let multiple = ring.lcm(&f, &h, &NONE).unwrap();
    let product = ring.mul(&f, &h);
    assert!(ring.mul(&multiple, &common) == ring.gcd(&product, &product, &NONE).unwrap());
}

fn check_ring<R: Divisors>(base: &R, random: &mut Random, digits: usize) {
    // How many terms, and the largest exponents.
    let shapes: [([usize; 3], &[usize], bool); 8] = [
        ([2, 2, 2], &[1, 1], true),
        ([3, 2, 3], &[2, 2], true),
        ([2, 3, 2], &[1, 2, 1], true),
        ([1, 3, 3], &[2, 2, 2], true),
        ([5, 5, 5], &[9], false),
        ([12, 9, 15], &[3, 5, 4], false),
        ([9, 9, 9], &[2, 0, 7, 3, 2], false),
        ([40, 40, 40], &[4, 5], false),
    ];
    for (order, (counts, largest, is_small)) in
        ORDERS.into_iter().flat_map(|order| shapes.map(|shape| (order, shape)))
    {
        let ring = MPolyRing::new(base.clone(), names(largest.len()), order).unwrap();
        for _ in 0..3 {
            let polynomials = counts.map(|n| random_poly(&ring, random, n, largest, digits));
            check(&ring, &polynomials, is_small);
        }
    }
}

#[test]
fn over_the_integers_and_fractions() {
    let mut random = Random::new(61);
    check_ring(&ZZ, &mut random, 1);
    check_ring(&ZZ, &mut random, 4);
    check_ring(&QQ, &mut random, 1);
}

#[test]
fn over_large_fields() {
    let mut random = Random::new(62);
    for p in [101, 65_537, (1 << 61) - 1, u64::MAX - 58] {
        check_ring(&PrimeField::new(p).unwrap(), &mut random, 1);
    }
    let long = LongPrimeField::trusting(Integer::from(2).power(127) - Integer::ONE).unwrap();
    check_ring(&long, &mut random, 3);
    check_ring(&SmallField::new(2, 15, "a", &NONE).unwrap(), &mut random, 1);
}

#[test]
fn over_small_fields() {
    let mut random = Random::new(63);
    for p in [2, 3, 5, 7] {
        check_ring(&PrimeField::new(p).unwrap(), &mut random, 1);
    }
}

/// All polynomials with small exponents over a field with a few elements.
fn all_polys(ring: &MPolyRing<PrimeField>, largest: &[u64; 2]) -> Vec<MPoly<u64>> {
    let p = ring.base().modulus().value();
    let monomials: Vec<_> =
        (0..=largest[0]).flat_map(|i| (0..=largest[1]).map(move |j| [i, j])).collect();
    let poly = |mut n: u64| {
        let digits = monomials.iter().map(|&exponents| {
            let digit = n % p;
            n /= p;
            (exponents, digit)
        });
        ring.from_terms(digits.collect::<Vec<_>>()).unwrap()
    };
    (0..p.pow(monomials.len() as u32)).map(poly).collect()
}

/// Among all common divisors, the greatest one is a multiple of all others.
fn check_all_pairs(ring: &MPolyRing<PrimeField>, largest: &[u64; 2]) {
    let all = all_polys(ring, largest);
    let divisors = |f: &MPoly<u64>| -> Vec<bool> {
        all[1..].iter().map(|g| ring.divide(f, g).is_ok()).collect()
    };
    let table: Vec<Vec<bool>> = all.iter().map(divisors).collect();
    let pairs = (0..all.len()).flat_map(|i| (i.max(1)..all.len()).map(move |k| (i, k)));
    for (i, k) in pairs {
        let common = ring.gcd(&all[i], &all[k], &NONE).unwrap();
        assert_eq!(common.coefficients()[0], 1);
        // The divisors of the answer, which is one of all, are the common divisors of both.
        let both = table[i].iter().zip(&table[k]).map(|(a, b)| *a && *b);
        let place = all.iter().position(|f| *f == common).unwrap();
        assert!(both.eq(table[place].iter().copied()), "{:?} {:?}", all[i], all[k]);
    }
}

#[test]
fn all_pairs_of_small_polynomials() {
    for (p, largest) in [(2, [2, 1]), (3, [1, 1])] {
        let field = PrimeField::new(p).unwrap();
        check_all_pairs(&MPolyRing::new(field, ["x", "y"], Order::Grevlex).unwrap(), &largest);
    }
}

/// Over a field that is too small for a search, an answer is right or there is none.
#[test]
fn over_fields_without_room() {
    let mut random = Random::new(64);
    let field = SmallField::new(2, 2, "a", &NONE).unwrap();
    let ring = MPolyRing::new(field, names(3), Order::Lex).unwrap();
    let mut answers = 0;
    for _ in 0..40 {
        let [g, a, b] = [3, 3, 3].map(|n| random_poly(&ring, &mut random, n, &[2, 2, 2], 1));
        let (f, h) = (ring.mul(&g, &a), ring.mul(&g, &b));
        let common = ring.gcd(&f, &h, &NONE);
        if common.is_ok() {
            answers += 1;
            assert!(common == Ok(by_the_book(&ring, &f, &h)));
        } else {
            assert!(matches!(common, Err(Error::Unsupported(_))));
        }
    }
    assert!(answers > 20);
}

#[test]
fn over_an_extension_field() {
    let base = PrimeField::new(1_000_003).unwrap();
    let field = ExtensionField::new(base, 2, "a", &NONE).unwrap();
    check_ring(&field, &mut Random::new(65), 1);
}

/// A polynomial from its terms.
fn poly<const N: usize>(
    ring: &MPolyRing<sorrel_ring::Integers>,
    terms: &[(i64, [u64; N])],
) -> MPoly<Integer> {
    ring.from_terms(terms.iter().map(|&(c, exponents)| (exponents, Integer::from(c)))).unwrap()
}

#[test]
fn simple_cases() {
    for order in ORDERS {
        let ring = MPolyRing::new(ZZ, ["x", "y", "z"], order).unwrap();
        let gcd = |a: &[(i64, [u64; 3])], b: &[(i64, [u64; 3])]| {
            ring.text(&ring.gcd(&poly(&ring, a), &poly(&ring, b), &NONE).unwrap())
        };
        assert_eq!(gcd(&[], &[]), "0");
        assert_eq!(gcd(&[], &[(-6, [1, 0, 2])]), "6*x*z**2");
        assert_eq!(gcd(&[(4, [1, 3, 0])], &[(-6, [2, 0, 2])]), "2*x");
        assert_eq!(gcd(&[(4, [0, 0, 0])], &[(6, [1, 0, 0]), (8, [0, 0, 0])]), "2");
        // Only one of both has z: x y + y^2 and x z + y z.
        let common = gcd(&[(1, [1, 1, 0]), (1, [0, 2, 0])], &[(1, [1, 0, 1]), (1, [0, 1, 1])]);
        assert_eq!(common, "x + y");
        // Exponents far beyond every list, but with a common factor.
        let far = 1 << 40;
        let common = gcd(
            &[(1, [2 * far, 0, 0]), (-1, [0, 2 * far, 0])],
            &[(1, [3 * far, 0, 0]), (-1, [0, 3 * far, 0])],
        );
        assert_eq!(common, format!("x**{far} - y**{far}"));
    }
}

/// A common divisor that is found with the other sign still gets the one of the ring's order. Here
/// the coefficient of the highest power of x1 in the answer is below 0, though its highest term in
/// the order is above 0.
#[test]
fn sign_of_the_order() {
    let ring = MPolyRing::new(ZZ, names(4), Order::Grevlex).unwrap();
    let p = [(73216993479065, [2, 0, 0, 2]), (-9540611805, [0, 2, 0, 2]), (-105141, [0, 1, 1, 0])];
    let p = poly(&ring, &[p[0], p[1], p[2], (1811533965, [0, 0, 0, 2])]);
    let q = [(-17863450612, [2, 2, 1, 2]), (-248, [0, 0, 2, 2]), (-9796, [2, 0, 0, 0])];
    let q = poly(&ring, &[q[0], q[1], q[2], (-11627642073345, [0, 0, 2, 0])]);
    let slope = ring.derivative(&q, 0).unwrap();
    assert_eq!(ring.gcd(&ring.mul(&p, &q), &ring.mul(&p, &slope), &NONE), Ok(p));
}

/// No memory is large enough for a list of all powers here.
#[test]
fn exponents_that_are_too_large() {
    let ring = MPolyRing::new(ZZ, ["x", "y", "z"], Order::Lex).unwrap();
    let h = poly(&ring, &[(1, [1 << 40, 0, 0]), (1, [1, 1, 0]), (1, [0, 0, 1])]);
    let sum = poly(&ring, &[(1, [1, 0, 0]), (1, [0, 1, 0])]);
    let common = ring.gcd(&ring.mul(&h, &sum), &ring.mul(&h, &h), &NONE);
    assert!(matches!(common, Err(Error::Unsupported(_) | Error::Stopped(Stop::Memory))));
}

#[test]
fn no_variables_and_many() {
    let ring = MPolyRing::new(ZZ, names(0), Order::Lex).unwrap();
    let [six, four] = [6, -4].map(|c: i64| ring.constant(c.into()));
    assert_eq!(ring.gcd(&six, &four, &NONE), Ok(ring.constant(2.into())));
    // (x0 + x1 + ... + 1) times two others
    let ring = MPolyRing::new(ZZ, names(60), Order::Grlex).unwrap();
    let all = (0..60).map(|i| ring.generator(i).unwrap());
    let sum = all.fold(ring.one(), |sum, x| ring.add(&sum, &x));
    let [a, b] = [3, 50].map(|i| ring.add(&ring.generator(i).unwrap(), &ring.one()));
    check(&ring, &[sum, a, b], false);
}

#[test]
fn common_divisors_of_lists() {
    let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    let list =
        vec![ring.mul(&x, &y), ring.zero(), ring.mul(&x, &x), ring.add(&x, &ring.mul(&x, &y))];
    assert_eq!(ring.gcd_of_all(list, &NONE), Ok(x.clone()));
    assert_eq!(ring.gcd_of_all(vec![], &NONE), Ok(ring.zero()));
    assert_eq!(ring.gcd_of_all(vec![ring.negate(&y)], &NONE), Ok(y.clone()));
    let f = ring.mul(&ring.add(&x, &y), &ring.add(&y, &ring.one()));
    let (content, rest) = ring.primitive_part_in(&f, 0, &NONE).unwrap();
    assert_eq!([ring.text(&content), ring.text(&rest)], ["y + 1", "x + y"]);
    assert_eq!(ring.primitive_part_in(&ring.zero(), 0, &NONE), Ok((ring.zero(), ring.zero())));
    assert!(ring.primitive_part_in(&f, 2, &NONE).is_err());
}

/// Whether the numbers in a polynomial over ZZ have only 1 and -1 as common divisors.
fn is_primitive(f: &MPoly<Integer>) -> bool {
    f.coefficients().iter().fold(Integer::ZERO, |common, c| common.gcd(c)).is_one()
}

#[test]
fn common_numbers() {
    let mut random = Random::new(67);
    let ring = MPolyRing::new(ZZ, names(3), Order::Lex).unwrap();
    for digits in [1, 1, 1, 3] {
        let f = random_poly(&ring, &mut random, 6, &[2, 3, 1], 1);
        let f = ring.mul(&f, &ring.constant(integer(&mut random, digits)));
        let (content, rest) = ring.primitive_part(&f);
        assert!(!content.is_negative() && is_primitive(&rest));
        assert!(ring.mul(&ring.constant(content), &rest) == f);
    }
    assert_eq!(ring.primitive_part(&ring.zero()), (Integer::ZERO, ring.zero()));
}

#[test]
fn common_fractions() {
    let mut random = Random::new(68);
    let ring = MPolyRing::new(QQ, names(3), Order::Lex).unwrap();
    for digits in [1, 1, 1, 3] {
        let f = random_poly(&ring, &mut random, 6, &[2, 3, 1], 1);
        let [a, b] = [0; 2].map(|_| integer(&mut random, digits));
        let f = ring.mul(&f, &ring.constant(Fraction::new(a, b).unwrap()));
        let (content, rest) = ring.primitive_part(&f);
        assert!(!content.is_negative());
        assert!(ring.mul(&ring.constant(content), &rest) == f);
        let to_whole = |c: &Fraction| Ok(c.to_integer().unwrap().clone());
        assert!(is_primitive(&ring.with_base(ZZ).convert(&ring, &rest, to_whole).unwrap()));
    }
    assert_eq!(ring.primitive_part(&ring.zero()), (Fraction::from(0), ring.zero()));
}

#[test]
fn limits_stop_the_search() {
    let mut random = Random::new(66);
    let ring = MPolyRing::new(ZZ, names(4), Order::Lex).unwrap();
    let [g, a, b] = [200, 200, 200].map(|n| random_poly(&ring, &mut random, n, &[9; 4], 1));
    let (f, h) = (ring.mul(&g, &a), ring.mul(&g, &b));
    let started = std::time::Instant::now();
    let limits = Limits::none().with_seconds(0.02).unwrap();
    assert_eq!(ring.gcd(&f, &h, &limits), Err(Error::Stopped(Stop::Time)));
    assert!(started.elapsed().as_secs_f64() < 0.5);
}
