//! The laws of every ring in this crate, on numbers that are often done wrong.

use sorrel_base::{Error, Limits, Random, Stop};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::{
    EuclideanDomain, LongPrimeField, LongResiduesModN, PrimeField, QQ, ResiduesModN, Ring, ZZ,
    laws, lists,
};

/// Numbers of all sizes up to so many digits, and both signs.
fn integers(seed: u64, count: usize, most: usize) -> Vec<Integer> {
    let mut random = Random::new(seed);
    let mut list = [0, 1, -1, i64::MAX, i64::MIN].map(Integer::from).to_vec();
    while list.len() < count {
        let size = 1 + random.below(most);
        let mut digits = random.digits(size, list.len() % 3);
        digits[size - 1] >>= random.below(64);
        list.push(Integer::from_digits(random.below(2) == 0, &digits));
    }
    list
}

fn check<R: Ring>(ring: &R, integers: &[Integer]) {
    let elements: Vec<_> = integers.iter().map(|n| ring.integer(n)).collect();
    if let Err(error) = laws::check(ring, &elements) {
        panic!("{ring:?}: {error}");
    }
}

#[test]
fn integers_and_fractions() {
    check(&ZZ, &integers(1, 12, 3));
    let below = integers(3, 20, 2).into_iter().filter(|n| !n.is_zero());
    let pairs = integers(2, 12, 2).into_iter().zip(below);
    let fractions: Vec<_> = pairs.map(|(a, b)| Fraction::new(a, b).unwrap()).collect();
    assert_eq!(laws::check(&QQ, &fractions), Ok(()));
}

#[test]
fn powers_that_no_memory_can_hold() {
    let exponent = Integer::from(2).power(92);
    // The time is over from the start, so the answer has to come before anything is computed. The first
    // digit of the exponent alone stands for a number of 50 MB.
    let limits = Limits::none().with_seconds(0.0).unwrap();
    let refused = Error::Stopped(Stop::Memory);
    let third = Fraction::new(Integer::ONE, Integer::from(3)).unwrap();
    assert_eq!(ZZ.power_long(&Integer::from(3), &exponent, &limits), Err(refused.clone()));
    assert_eq!(QQ.power_long(&third, &exponent, &limits), Err(refused));
    let odd = exponent + Integer::ONE;
    for short in [0, 1, -1].map(Integer::from) {
        assert_eq!(ZZ.power_long(&short, &odd, &Limits::none()), Ok(short));
    }
}

#[test]
fn integers_mod_n() {
    let numbers = integers(4, 12, 2);
    for n in [1, 2, 12, (1 << 32) - 1, u64::MAX] {
        check(&ResiduesModN::new(n).unwrap(), &numbers);
        check(&LongResiduesModN::new(n.into()).unwrap(), &numbers);
    }
    check(&LongResiduesModN::new(Integer::from(10).power(50)).unwrap(), &numbers);
}

#[test]
fn prime_fields() {
    let numbers = integers(5, 12, 2);
    for p in [2, 3, 1_073_741_789, 18_446_744_073_709_551_557] {
        let field = PrimeField::new(p).unwrap();
        check(&field, &numbers);
        for n in &numbers {
            let a = field.integer(n);
            assert_eq!(field.inverse(&a).is_err(), a == 0);
        }
    }
    check(&LongPrimeField::trusting(Integer::from(2).power(127) - 1).unwrap(), &numbers);
    assert!(PrimeField::new(0).is_err() && PrimeField::new(1).is_err());
}

/// Products of long lists, compared with sums of single products.
fn check_long_products<R: Ring>(ring: &R, a: &[R::Element], b: &[R::Element]) {
    let product = ring.mul_polys(a, b, &Limits::none()).unwrap();
    let mut slow = vec![ring.zero(); a.len() + b.len() - 1];
    for (i, a) in a.iter().enumerate() {
        b.iter().zip(&mut slow[i..]).for_each(|(b, sum)| ring.add_product(sum, a, b));
    }
    assert!(product == slow, "{ring:?}: {} and {} coefficients", a.len(), b.len());
}

#[test]
fn long_polynomials() {
    let [field, word] =
        [1_073_741_789, 18_446_744_073_709_551_557].map(|p| PrimeField::new(p).unwrap());
    let long = LongPrimeField::trusting(Integer::from(2).power(127) - 1).unwrap();
    for (count, digits) in [(7, 1), (9, 2), (30, 1), (45, 1), (61, 1), (100, 2), (70, 7), (20, 40)]
    {
        let (a, b) = (integers(6, count, digits), integers(7, 2 * count / 3 + 5, digits));
        check_long_products(&ZZ, &a, &b);
        check_long_products(&ZZ, &b, &a);
        let into = |list: &[Integer]| list.iter().map(|n| field.integer(n)).collect::<Vec<_>>();
        check_long_products(&field, &into(&a), &into(&b));
        let into = |list: &[Integer]| list.iter().map(|n| word.integer(n)).collect::<Vec<_>>();
        check_long_products(&word, &into(&a), &into(&b));
        let into = |list: &[Integer]| list.iter().map(|n| long.integer(n)).collect::<Vec<_>>();
        check_long_products(&long, &into(&a), &into(&b));
        let into = |list: &[Integer]| {
            let fraction = |(i, n): (usize, &Integer)| Fraction::new(n.clone(), 1 + i as i64 % 7);
            list.iter().enumerate().map(|pair| fraction(pair).unwrap()).collect::<Vec<_>>()
        };
        check_long_products(&QQ, &into(&a), &into(&b));
    }
}

/// Coefficients that are as large as their number of bits allows, so that the sums are as well.
#[test]
fn largest_coefficients() {
    for (count, bits) in [(4, 62), (20, 63), (40, 61), (59, 60), (20, 2560), (70, 2563)] {
        let largest = Integer::from(2).power(bits) - 1;
        let (a, b) = (vec![largest.clone(); count], vec![-&largest; count + 9]);
        check_long_products(&ZZ, &a, &a);
        check_long_products(&ZZ, &a, &b);
        // As matrices, a row times a column has the same sum.
        let shape = [1, count, 1];
        let entry = ZZ.mul_matrices(shape, &a, &b[..count], &Limits::none()).unwrap();
        assert_eq!(entry, [-(&largest * &largest) * Integer::from(count)]);
    }
}

#[test]
fn values_of_long_polynomials() {
    let numbers = integers(9, 80, 2);
    for count in [0, 1, 2, 15, 16, 17, 31, 32, 33, 47, 63, 64, 65, 79] {
        let f = &numbers[..count];
        let points = [0, 1, -1, 3, -70].map(Integer::from);
        for (x, value) in points.iter().zip(ZZ.values(f, &points, &Limits::none()).unwrap()) {
            assert_eq!(Ok(value), lists::value(&ZZ, f, x, &Limits::none()), "{count} at {x}");
        }
        let fraction = |(n, d): (&Integer, i64)| Fraction::new(n.clone(), d % 9 + 1).unwrap();
        let f: Vec<_> = f.iter().zip(1..).map(fraction).collect();
        let points = [(0, 1), (5, 1), (-7, 3), (1, 12)].map(|(a, b)| Fraction::new(a, b).unwrap());
        for (x, value) in points.iter().zip(QQ.values(&f, &points, &Limits::none()).unwrap()) {
            assert_eq!(Ok(value), lists::value(&QQ, &f, x, &Limits::none()), "{count} at {x}");
        }
    }
}

/// Finds a number again by its remainders.
fn check_remainders(x: &Integer, m: &Integer, n: &Integer) {
    let [a, b] = [m, n].map(|m| x.div_rem(m).unwrap().1);
    let y = ZZ.combine([&a, m], [&b, n], &Limits::none()).unwrap();
    assert!((&y - &a).checked_quotient(m).is_some(), "{y} mod {m}");
    assert!((&y - &b).checked_quotient(n).is_some(), "{y} mod {n}");
    assert!(y.abs() <= m.lcm(n) + m.abs());
}

#[test]
fn chinese_remainders() {
    let numbers: Vec<_> = integers(8, 14, 2).into_iter().filter(|m| !m.is_zero()).collect();
    for m in &numbers {
        numbers.iter().for_each(|n| check_remainders(&numbers[9], m, n));
    }
    let [zero, one, two, four] = [0, 1, 2, 4].map(Integer::from);
    assert!(ZZ.combine([&zero, &two], [&one, &four], &Limits::none()).is_err());
}
