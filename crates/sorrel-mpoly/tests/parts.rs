//! Degrees, derivatives, values and symmetric polynomials, checked against their definitions.

mod common;

use common::{NONE, ORDERS, check_form, names, random_poly, table};
use sorrel_base::{Error, Random};
use sorrel_int::{Fraction, Integer};
use sorrel_mpoly::{MPoly, MPolyRing, Multivariate, Order};
use sorrel_ring::{PrimeField, QQ, ResiduesModN, Ring, ZZ};

/// The value by the definition: all terms, one after the other.
fn slow_value<R: Ring>(
    ring: &MPolyRing<R>,
    f: &MPoly<R::Element>,
    values: &[R::Element],
) -> R::Element {
    let base = ring.base();
    ring.terms(f).fold(base.zero(), |sum, (exponents, c)| {
        let powers = values.iter().zip(exponents).map(|(x, e)| base.power(x, e));
        base.add(&sum, &powers.fold(c.clone(), |product, x| base.mul(&product, &x)))
    })
}

fn check_degrees<R: Ring>(ring: &MPolyRing<R>, f: &MPoly<R::Element>) {
    let exponents: Vec<_> = table(ring, f).into_keys().collect();
    let count = ring.variables().len();
    let degrees = (0..count).map(|i| exponents.iter().map(|e| e[i]).max()).collect::<Option<_>>();
    assert_eq!(ring.degrees(f), degrees);
    assert_eq!(ring.total_degree(f), exponents.iter().map(|e| e.iter().sum()).max());
}

/// Puts the parts together again.
fn check_parts<R: Multivariate>(ring: &MPolyRing<R>, f: &MPoly<R::Element>) {
    for i in 0..ring.variables().len() {
        let x = ring.generator(i).unwrap();
        let mut sum = ring.zero();
        for (e, part) in ring.coefficients_in(f, i).unwrap() {
            check_form(ring, &part);
            assert_eq!(ring.degrees(&part).unwrap()[i], 0);
            sum = ring.add(&sum, &ring.mul(&part, &ring.power(&x, e)));
        }
        assert!(sum == *f);
    }
    let parts = ring.homogeneous_parts(f);
    assert!(parts.is_sorted_by(|a, b| a.0 > b.0));
    for (degree, part) in &parts {
        check_form(ring, part);
        assert!(ring.terms(part).all(|(exponents, _)| exponents.iter().sum::<u64>() == *degree));
    }
    assert!(parts.iter().fold(ring.zero(), |sum, (_, part)| ring.add(&sum, part)) == *f);
}

#[test]
fn degrees_and_parts() {
    let mut random = Random::new(41);
    let shapes = [&[3, 5][..], &[2, 2, 2, 2], &[100, 3, 1], &[7], &[1; 40]];
    for (order, largest) in ORDERS.into_iter().flat_map(|order| shapes.map(|shape| (order, shape)))
    {
        let ring = MPolyRing::new(ZZ, names(largest.len()), order).unwrap();
        for count in [0, 1, 2, 30] {
            let f = random_poly(&ring, &mut random, count, largest, 2);
            check_degrees(&ring, &f);
            check_parts(&ring, &f);
        }
    }
}

#[test]
fn single_coefficients() {
    let mut random = Random::new(42);
    for order in ORDERS {
        let ring = MPolyRing::new(ZZ, names(3), order).unwrap();
        let f = random_poly(&ring, &mut random, 40, &[3, 3, 3], 1);
        let terms = table(&ring, &f);
        for i in 0..5u64.pow(3) {
            let exponents = vec![i / 25, i / 5 % 5, i % 5];
            let expected = terms.get(&exponents).cloned().unwrap_or(Integer::ZERO);
            assert_eq!(ring.coefficient(&f, &exponents), Ok(expected));
        }
        assert_eq!(ring.coefficient(&f, &[1 << 40, 0, 0]), Ok(Integer::ZERO));
        assert_eq!(ring.coefficient(&ring.zero(), &[0, 0, 0]), Ok(Integer::ZERO));
        assert!(matches!(ring.coefficient(&f, &[0, 0]), Err(Error::Invalid(_))));
    }
}

/// The rule for products, and the definition for single terms.
fn check_derivative<R: Multivariate>(ring: &MPolyRing<R>, random: &mut Random) {
    let [f, g] = [12, 9].map(|count| random_poly(ring, random, count, &[7, 4, 9], 2));
    for i in 0..3 {
        let derivative = |f: &MPoly<R::Element>| ring.derivative(f, i).unwrap();
        let sum = ring.add(&ring.mul(&derivative(&f), &g), &ring.mul(&f, &derivative(&g)));
        assert!(derivative(&ring.mul(&f, &g)) == sum);
        let mut slow = ring.zero();
        for (mut exponents, c) in ring.terms(&f).filter(|(exponents, _)| exponents[i] > 0) {
            let c = ring.base().mul(c, &ring.base().integer(&exponents[i].into()));
            exponents[i] -= 1;
            slow = ring.add(&slow, &ring.from_terms([(exponents, c)]).unwrap());
        }
        check_form(ring, &derivative(&f));
        assert!(derivative(&f) == slow);
    }
}

#[test]
fn derivatives() {
    let mut random = Random::new(43);
    for order in ORDERS {
        check_derivative(&MPolyRing::new(ZZ, names(3), order).unwrap(), &mut random);
        let ring = MPolyRing::new(ResiduesModN::new(12).unwrap(), names(3), order).unwrap();
        check_derivative(&ring, &mut random);
        // Here the power 7 of a variable has the derivative 0.
        let ring = MPolyRing::new(PrimeField::new(7).unwrap(), names(3), order).unwrap();
        check_derivative(&ring, &mut random);
    }
}

#[test]
fn integrals() {
    let mut random = Random::new(44);
    for order in ORDERS {
        let ring = MPolyRing::new(QQ, names(3), order).unwrap();
        let f = random_poly(&ring, &mut random, 30, &[7, 7, 1], 2);
        for i in 0..3 {
            let integral = ring.integral(&f, i, &NONE).unwrap();
            check_form(&ring, &integral);
            assert!(ring.derivative(&integral, i) == Ok(f.clone()));
            assert!(ring.terms(&integral).all(|(exponents, _)| exponents[i] > 0));
        }
        let ring = MPolyRing::new(ZZ, ["x", "y"], order).unwrap();
        let [x, one] = [ring.generator(0).unwrap(), ring.one()];
        assert_eq!(ring.integral(&one, 0, &NONE), Ok(x.clone()));
        assert!(matches!(ring.integral(&x, 0, &NONE), Err(Error::NotInvertible(_))));
        assert!(matches!(ring.integral(&x, 2, &NONE), Err(Error::Invalid(_))));
        assert!(matches!(ring.derivative(&x, 2), Err(Error::Invalid(_))));
        let largest = ring.from_terms([([(1 << 63) - 1, 0], Integer::ZERO + 1)]).unwrap();
        assert!(ring.derivative(&largest, 0).is_ok());
        assert!(ring.integral(&largest, 0, &NONE).is_err());
    }
}

fn check_values<R: Multivariate>(base: R, order: Order, random: &mut Random) {
    let ring = MPolyRing::new(base, names(3), order).unwrap();
    let f = random_poly(&ring, random, 40, &[5, 9, 3], 2);
    let values: Vec<_> =
        (0..3).map(|_| ring.base().integer(&(random.below(50) as i64 - 25).into())).collect();
    let value = slow_value(&ring, &f, &values);
    assert_eq!(ring.value(&f, &values, &NONE), Ok(value.clone()));
    let numbered: Vec<_> = values.iter().cloned().enumerate().collect();
    assert!(ring.evaluate(&f, &numbered, &NONE) == Ok(ring.constant(value)));
    // Some variables first and the others after them.
    for i in 0..3 {
        let part = ring.evaluate(&f, &numbered[i..=i], &NONE).unwrap();
        check_form(&ring, &part);
        assert!(ring.degrees(&part).is_none_or(|degrees| degrees[i] == 0));
        let constants: Vec<_> = values.iter().map(|x| ring.constant(x.clone())).collect();
        let mut mixed: Vec<_> = (0..3).map(|k| ring.generator(k).unwrap()).collect();
        mixed[i].clone_from(&constants[i]);
        assert!(ring.compose(&f, &ring, &mixed, &NONE) == Ok(part.clone()));
        assert_eq!(ring.value(&part, &values, &NONE), ring.value(&f, &values, &NONE));
    }
}

#[test]
fn values() {
    let mut random = Random::new(45);
    for order in ORDERS {
        for _ in 0..5 {
            check_values(ZZ, order, &mut random);
            check_values(QQ, order, &mut random);
            check_values(PrimeField::new(5).unwrap(), order, &mut random);
            check_values(ResiduesModN::new(1 << 20).unwrap(), order, &mut random);
        }
    }
}

#[test]
fn values_of_small_polynomials() {
    let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Grevlex).unwrap();
    let f = ring.from_terms([([1 << 40, 3], Integer::from(5)), ([0, 1], 1.into())]).unwrap();
    let value = |x: i64, y: i64| ring.value(&f, &[x.into(), y.into()], &NONE);
    assert_eq!(value(1, 2), Ok(42.into()));
    assert_eq!(value(-1, 0), Ok(0.into()));
    assert_eq!(value(0, 7), Ok(7.into()));
    assert_eq!(ring.value(&ring.zero(), &[1.into(), 2.into()], &NONE), Ok(0.into()));
    assert!(matches!(ring.value(&f, &[1.into()], &NONE), Err(Error::Invalid(_))));
    assert!(matches!(ring.evaluate(&f, &[(2, 1.into())], &NONE), Err(Error::Invalid(_))));
    // The first number of a variable counts.
    let twice = ring.evaluate(&f, &[(0, 1.into()), (0, 9.into())], &NONE).unwrap();
    assert_eq!(ring.text(&twice), "5*y**3 + y");
    let half = Fraction::new(1, 2).unwrap();
    let g = ring.from_terms([([2, 1], Integer::from(3)), ([0, 0], 1.into())]).unwrap();
    let constant = |c: &Integer| Fraction::from(c.clone());
    let value = ring.value_in(&g, &QQ, &[half.clone(), half], constant, &NONE);
    assert_eq!(value, Fraction::new(11, 8));
}

/// Putting polynomials in the places of variables and then numbers is the same as numbers at once.
#[test]
fn compositions() {
    let mut random = Random::new(46);
    for order in ORDERS {
        let from = MPolyRing::new(ZZ, names(3), Order::Lex).unwrap();
        let into = MPolyRing::new(ZZ, ["a", "b"], order).unwrap();
        for _ in 0..5 {
            let f = random_poly(&from, &mut random, 9, &[3, 2, 4], 1);
            let values = [0, 1, 2].map(|k| random_poly(&into, &mut random, 3 * k, &[2, 2], 1));
            let g = from.compose(&f, &into, &values, &NONE).unwrap();
            check_form(&into, &g);
            let point = [3, -2].map(Integer::from);
            let inner = values.map(|h| into.value(&h, &point, &NONE).unwrap());
            assert_eq!(into.value(&g, &point, &NONE), from.value(&f, &inner, &NONE));
        }
    }
}

#[test]
fn other_variables() {
    let mut random = Random::new(47);
    let same = |c: &Integer| Ok(c.clone());
    for order in ORDERS {
        let small = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
        let large = MPolyRing::new(ZZ, ["y", "t", "x"], order).unwrap();
        let [f, g] = [0, 1].map(|_| random_poly(&small, &mut random, 9, &[4, 9], 2));
        let there = |f: &MPoly<Integer>| large.convert(&small, f, same).unwrap();
        assert!(large.mul(&there(&f), &there(&g)) == there(&small.mul(&f, &g)));
        assert!(small.convert(&large, &there(&f), same) == Ok(f.clone()));
        let t = large.add(&there(&f), &large.generator(1).unwrap());
        assert!(matches!(small.convert(&large, &t, same), Err(Error::Invalid(_))));
    }
}

#[test]
fn other_coefficients() {
    let mut random = Random::new(49);
    let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Grlex).unwrap();
    let field = ring.with_base(PrimeField::new(3).unwrap());
    let [f, g] = [0, 1].map(|_| random_poly(&ring, &mut random, 9, &[4, 9], 2));
    let modulo =
        |f: &MPoly<Integer>| field.convert(&ring, f, |c| Ok(field.base().integer(c))).unwrap();
    assert!(field.add(&modulo(&f), &modulo(&g)) == modulo(&ring.add(&f, &g)));
    assert!(field.mul(&modulo(&f), &modulo(&g)) == modulo(&ring.mul(&f, &g)));
}

/// The sum of a polynomial over all ways to change the places of three variables.
fn symmetric_sum<R: Multivariate>(ring: &MPolyRing<R>, f: &MPoly<R::Element>) -> MPoly<R::Element> {
    let x = [0, 1, 2].map(|i| ring.generator(i).unwrap());
    let mut sum = ring.zero();
    for places in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        let values = places.map(|place| x[place].clone());
        sum = ring.add(&sum, &ring.compose(f, ring, &values, &NONE).unwrap());
    }
    sum
}

/// Puts the symmetric part together again, and gives the rest.
fn check_symmetrize<R: Multivariate>(
    ring: &MPolyRing<R>,
    f: &MPoly<R::Element>,
) -> MPoly<R::Element> {
    let (p, rest) = ring.symmetrize(f, &NONE).unwrap();
    let elementary = [1, 2, 3].map(|k| ring.symmetric_poly(k, &NONE).unwrap());
    let sum = ring.compose(&p, ring, &elementary, &NONE).unwrap();
    assert!(ring.add(&sum, &rest) == *f);
    assert!(ring.terms(&rest).all(|(e, _)| e[0] < e[1] || e[1] < e[2]));
    rest
}

#[test]
fn symmetric_polynomials() {
    let mut random = Random::new(48);
    for order in ORDERS {
        let ring = MPolyRing::new(ZZ, names(3), order).unwrap();
        for count in [0, 1, 3, 8] {
            let f = random_poly(&ring, &mut random, count, &[3, 3, 3], 1);
            check_symmetrize(&ring, &f);
            assert!(check_symmetrize(&ring, &symmetric_sum(&ring, &f)).is_empty());
        }
    }
}

#[test]
fn elementary_symmetric_polynomials() {
    // The coefficients of (1 + x0) (1 + x1) ... are their sums.
    for order in ORDERS {
        let ring = MPolyRing::new(ZZ, names(6), order).unwrap();
        let add_one = |i| ring.add(&ring.one(), &ring.generator(i).unwrap());
        let product = (0..6).fold(ring.one(), |product, i| ring.mul(&product, &add_one(i)));
        for (degree, part) in ring.homogeneous_parts(&product) {
            assert!(ring.symmetric_poly(degree as usize, &NONE) == Ok(part));
        }
        assert_eq!(ring.symmetric_poly(7, &NONE), Ok(ring.zero()));
    }
    let ring = MPolyRing::new(ZZ, names(90), Order::Lex).unwrap();
    assert!(matches!(ring.symmetric_poly(45, &NONE), Err(Error::Stopped(_))));
    let ring = MPolyRing::new(ZZ, names(0), Order::Lex).unwrap();
    let five = ring.constant(5.into());
    assert_eq!(ring.symmetrize(&five, &NONE), Ok((five, ring.zero())));
}

/// Checks that each polynomial comes before the next. A term is (exponent of x, exponent of y, number).
fn check_sorted(count: usize, sorted: &[&[(u64, u64, i64)]]) {
    let ring = MPolyRing::new(ZZ, names(2), Order::Lex).unwrap();
    let poly = |terms: &&[(u64, u64, i64)]| {
        ring.from_terms(terms.iter().map(|&(i, j, c)| ([i, j], c.into()))).unwrap()
    };
    let polys: Vec<_> = sorted.iter().map(poly).collect();
    for (i, f) in polys.iter().enumerate() {
        let orders = polys.iter().map(|g| ring.compare_as_lists(f, g, count));
        assert!(orders.eq((0..polys.len()).map(|j| i.cmp(&j))), "{count} {:?}", sorted[i]);
    }
}

#[test]
fn comparing_as_nested_lists() {
    // [[1], []], [[1, 0]], [[1, 1]] and [[2, 0]]
    check_sorted(2, &[&[(1, 0, 1)], &[(0, 1, 1)], &[(0, 1, 1), (0, 0, 1)], &[(0, 1, 2)]]);
    // With one list the coefficients are polynomials in y, which are compared by their numbers of terms
    // and then term by term: [9], [9, 1], [y], [y**2, 0, 0] and [y + 1].
    let above = &[(0, 1, 1), (0, 0, 1)][..];
    check_sorted(1, &[&[(0, 0, 9)], &[(1, 0, 9), (0, 0, 1)], &[(0, 1, 1)], &[(2, 2, 1)], above]);
}
