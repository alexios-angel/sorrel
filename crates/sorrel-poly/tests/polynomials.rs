//! Polynomials over several rings, checked in a second way each time.

use sorrel_base::{Error, Limits, Random};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::{Coefficients, Poly, PolyDivisor, PolyRing};
use sorrel_ring::{
    EuclideanDomain, Field, Integers, LongPrimeField, PrimeField, QQ, ResiduesModN, Ring, ZZ, laws,
    word_primes,
};

const NONE: Limits = Limits::none();

/// A list of integers with both signs, up to so many digits long.
fn integers(random: &mut Random, count: usize, digits: usize) -> Vec<Integer> {
    let mut number = || {
        let (size, kind) = (1 + random.below(digits), random.below(6));
        let mut digits = random.digits(size, kind);
        digits[size - 1] >>= 1 + random.below(63);
        Integer::from_digits(random.below(2) == 0, &digits)
    };
    (0..count).map(|_| number()).collect()
}

fn random_poly<R: Ring>(ring: &PolyRing<R>, random: &mut Random, count: usize) -> Vec<R::Element> {
    let coefficients = integers(random, count, 2);
    ring.from_integers(coefficients)
}

fn big_field() -> LongPrimeField {
    LongPrimeField::trusting(Integer::from(2).power(127) - 1).unwrap()
}

fn check_laws<R: Ring>(base: R) {
    let ring = PolyRing::new(base, "x");
    let mut random = Random::new(1);
    let mut list = vec![ring.zero(), ring.one(), ring.generator(), ring.from_integers([-1, 1])];
    list.extend([3, 5, 2].map(|count| random_poly(&ring, &mut random, count)));
    if let Err(error) = laws::check(&ring, &list) {
        panic!("{:?}: {error}", ring.base());
    }
}

#[test]
fn laws_of_a_ring() {
    check_laws(ZZ);
    check_laws(QQ);
    check_laws(PrimeField::new(2).unwrap());
    check_laws(PrimeField::new(1_073_741_789).unwrap());
    check_laws(ResiduesModN::new(12).unwrap());
    check_laws(big_field());
    check_laws(PolyRing::new(ZZ, "y"));
}

/// Division with every method, for lengths on both sides of the places where it changes.
fn check_division<F: Field>(field: F, sizes: &[(usize, usize)]) {
    let ring = PolyRing::new(field, "x");
    let mut random = Random::new(2);
    for &(m, n) in sizes {
        let (a, mut b) = (random_poly(&ring, &mut random, m), random_poly(&ring, &mut random, n));
        b.push(ring.base().one());
        for most in [0, m, 2 * m] {
            let divisor = PolyDivisor::new(&ring, &b, most, &NONE).unwrap();
            check_quotient(&ring, &a, &b, divisor.div_rem(&ring, &a, &NONE).unwrap());
        }
        let product = ring.mul(&a, &b);
        assert!(ring.divide_exactly(&product, &b, &NONE).unwrap() == a, "{m} by {n}");
    }
    assert_eq!(ring.div_rem_by_unit(&ring.one(), &[], &NONE), Err(Error::DivisionByZero));
}

fn check_quotient<R: Ring>(
    ring: &PolyRing<R>,
    a: &Poly<R>,
    b: &Poly<R>,
    (quotient, rest): (Poly<R>, Poly<R>),
) {
    let what = format!("{} by {} coefficients", a.len(), b.len());
    assert!(rest.len() < b.len(), "{what}");
    assert!(ring.add(&ring.mul(&quotient, b), &rest) == *a, "{what}");
}

#[test]
fn division() {
    let sizes =
        [(0, 3), (3, 0), (5, 5), (9, 3), (50, 20), (450, 210), (1000, 230), (900, 1), (700, 450)];
    check_division(PrimeField::new(2).unwrap(), &sizes);
    check_division(PrimeField::new(4_611_686_018_427_387_847).unwrap(), &sizes);
    check_division(big_field(), &sizes[..7]);
    check_division(QQ, &sizes[..5]);
}

fn check_pseudo_division(ring: &PolyRing<Integers>, a: &[Integer], b: &[Integer]) {
    let top = b[b.len() - 1].power((a.len() + 1).saturating_sub(b.len()) as u64);
    let divided = ring.pseudo_div_rem(a, b, &NONE).unwrap();
    check_quotient(ring, &ring.scaled(a, &top), &b.to_vec(), divided);
}

#[test]
fn division_without_a_field() {
    let ring = PolyRing::new(ZZ, "x");
    let mut random = Random::new(3);
    for (m, n) in [(5, 2), (12, 5), (3, 6), (30, 30)] {
        let (a, b) = (random_poly(&ring, &mut random, m), random_poly(&ring, &mut random, n));
        check_pseudo_division(&ring, &a, &b);
        let (quotient, rest) = ring.div_rem_partly(&a, &b, &NONE).unwrap();
        assert_eq!(ring.add(&ring.mul(&quotient, &b), &rest), a);
        let mut product = ring.mul(&a, &b);
        assert_eq!(ring.divide_exactly(&product, &b, &NONE), Ok(a));
        product[0] += 1;
        assert!(ring.divide_exactly(&product, &b, &NONE).is_err());
    }
}

/// Two polynomials with a common factor, and what has to be true for the common divisor.
fn check_gcd<R: Coefficients>(ring: &PolyRing<R>, random: &mut Random, sizes: [usize; 3]) {
    let [shared, a, b] = sizes.map(|count| random_poly(ring, random, count));
    let (a, b) = (ring.mul(&a, &shared), ring.mul(&b, &shared));
    let common = ring.gcd(&a, &b, &NONE).unwrap();
    let what = format!("{:?}: {sizes:?}", ring.base());
    if a.is_empty() && b.is_empty() {
        return assert!(common.is_empty(), "{what}");
    }
    let (left, right) = (ring.divide(&a, &common).unwrap(), ring.divide(&b, &common).unwrap());
    assert!(ring.divide(&common, &shared).is_ok(), "{what}");
    // What is left has no common factor: its resultant isn't zero.
    if !left.is_empty() && !right.is_empty() {
        let resultant = ring.resultant(&left, &right, &NONE).unwrap();
        assert!(!ring.base().is_zero(&resultant), "{what}");
        assert!(ring.gcd(&left, &right, &NONE).unwrap().len() == 1, "{what}");
    }
}

fn check_cofactors<F: Coefficients + Field>(field: F, sizes: &[[usize; 3]]) {
    let ring = PolyRing::new(field, "x");
    let mut random = Random::new(4);
    for &sizes in sizes {
        check_gcd(&ring, &mut random, sizes);
        let [shared, a, b] = sizes.map(|count| random_poly(&ring, &mut random, count));
        let (a, b) = (ring.mul(&a, &shared), ring.mul(&b, &shared));
        let [common, s, t] = ring.extended_gcd(&a, &b, &NONE).unwrap();
        assert!(common == ring.gcd(&a, &b, &NONE).unwrap(), "{sizes:?}");
        assert!(ring.add(&ring.mul(&s, &a), &ring.mul(&t, &b)) == common, "{sizes:?}");
        assert!(s.len() <= b.len().max(1) && t.len() <= a.len().max(1), "{sizes:?}");
    }
}

#[test]
fn common_divisors() {
    let sizes = [
        [0, 3, 3],
        [2, 0, 4],
        [2, 4, 0],
        [1, 1, 1],
        [1, 5, 9],
        [3, 9, 2],
        [10, 40, 40],
        [50, 200, 210],
        [1, 300, 299],
        [200, 260, 250],
        [120, 700, 90],
        [1, 1000, 999],
    ];
    check_cofactors(PrimeField::new(2).unwrap(), &sizes);
    check_cofactors(PrimeField::new(4_611_686_018_427_387_847).unwrap(), &sizes);
    // Short moduli do single steps for longer than others.
    check_cofactors(PrimeField::new(4_611_686_018_427_387_847).unwrap(), &[[5, 2800, 2790]]);
    check_cofactors(big_field(), &sizes[..10]);
    check_cofactors(QQ, &sizes[..6]);
    let ring = PolyRing::new(ZZ, "x");
    let mut random = Random::new(5);
    sizes[..8].iter().for_each(|&sizes| check_gcd(&ring, &mut random, sizes));
}

/// x and x + p look the same modulo p, the first prime that is tried.
#[test]
fn a_prime_that_makes_two_polynomials_the_same() {
    let ring = PolyRing::new(ZZ, "x");
    let p = word_primes().next().unwrap().characteristic();
    let (a, b) = (ring.generator(), ring.from_integers([p, Integer::ONE]));
    assert_eq!(ring.gcd(&a, &b, &NONE), Ok(ring.one()));
    assert_eq!(ring.gcd(&b, &a, &NONE), Ok(ring.one()));
}

#[test]
fn resultants() {
    // From the roots: the product of all differences.
    let ring = PolyRing::new(ZZ, "x");
    let mut random = Random::new(6);
    for (m, n) in [(1, 1), (2, 3), (3, 3), (5, 2)] {
        let (a, b) = (integers(&mut random, m, 1), integers(&mut random, n, 1));
        let slow = a.iter().flat_map(|a| b.iter().map(move |b| a - b)).product::<Integer>();
        let (f, g) = (ring.from_roots(&a, &NONE).unwrap(), ring.from_roots(&b, &NONE).unwrap());
        assert_eq!(ring.resultant(&f, &g, &NONE), Ok(slow));
        let pairs = (0..m).flat_map(|i| (0..i).map(move |j| (i, j)));
        let slow = pairs.map(|(i, j)| (&a[i] - &a[j]).power(2)).product::<Integer>();
        assert_eq!(ring.discriminant(&f, &NONE), Ok(slow));
    }
}

#[test]
fn discriminants() {
    // For x^2 + x/2 + 1/3 it is 1/4 - 4/3.
    let ring = PolyRing::new(QQ, "x");
    let half = |n, d| Fraction::new(n, d).unwrap();
    let f = vec![half(1, 3), half(1, 2), half(1, 1)];
    assert_eq!(ring.discriminant(&f, &NONE), Ok(half(-13, 12)));
    // The derivative of x^4 + x mod 2 is 1, two degrees lower than it looks.
    let ring = PolyRing::new(PrimeField::new(2).unwrap(), "x");
    assert_eq!(ring.discriminant(&[0, 1, 0, 0, 1], &NONE), Ok(1));
}

#[test]
fn values_and_interpolation() {
    let field = PrimeField::new(1_073_741_789).unwrap();
    let ring = PolyRing::new(field, "x");
    let mut random = Random::new(7);
    for (count, length) in [(1, 1), (5, 5), (64, 64), (65, 65), (200, 150), (333, 700)] {
        let f = random_poly(&ring, &mut random, length);
        let points: Vec<u64> = (0..count).map(|i| (i * i * 7 + i) % 1_073_741_789).collect();
        let values = ring.values(&f, &points, &NONE).unwrap();
        let slow: Vec<u64> = points.iter().map(|x| ring.value(&f, x)).collect();
        assert!(values == slow, "{count} points");
        let found = ring.interpolate(&points, &values, &NONE).unwrap();
        assert!(ring.values(&found, &points, &NONE).unwrap() == values, "{count} points");
        assert!(found.len() <= points.len() && (length as u64 > count || found == f));
    }
    assert!(ring.interpolate(&[1, 2, 1], &[1, 2, 3], &NONE).is_err());
    assert!(ring.interpolate(&[1], &[], &NONE).is_err());
}

#[test]
fn powers_and_compositions() {
    let ring = PolyRing::new(PrimeField::new(1_073_741_789).unwrap(), "x");
    let mut random = Random::new(8);
    for count in [2, 5, 9, 40] {
        let g = random_poly(&ring, &mut random, 4);
        let f = ring.add(&random_poly(&ring, &mut random, count), &ring.moved_up(&[1], count));
        let at = 12345;
        let composed = ring.compose(&f, &g, &NONE).unwrap();
        assert_eq!(ring.value(&composed, &at), ring.value(&f, &ring.value(&g, &at)));
        let divisor = PolyDivisor::new(&ring, &f, 2 * count, &NONE).unwrap();
        let power = divisor.power(&ring, &g, &Integer::from(77), &NONE).unwrap();
        let slow = divisor.remainder(&ring, &ring.power(&g, 77), &NONE).unwrap();
        assert_eq!(power, slow);
    }
}

#[test]
fn text() {
    let ring = PolyRing::new(QQ, "x");
    let f = [(-1, 2), (0, 1), (3, 4), (-1, 1), (1, 1)];
    let f: Vec<_> = f.into_iter().map(|(n, d)| Fraction::new(n, d).unwrap()).collect();
    assert_eq!(ring.text(&f), "x**4 - x**3 + 3*x**2/4 - 1/2");
    let outer = PolyRing::new(PolyRing::new(ZZ, "y"), "x");
    let y = outer.base().from_integers([1, 1]);
    assert_eq!(outer.text(&vec![y.clone(), y]), "(y + 1)*x + (y + 1)");
}
