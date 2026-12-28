//! Checks the laws that every ring has to obey. This is for tests, also for those of other crates.

use crate::Ring;
use sorrel_base::Limits;
use sorrel_int::Integer;

/// Tries the laws on all triples of these elements, and says which one is broken.
///
/// ```
/// use sorrel_ring::{ResiduesModN, laws};
/// let ring = ResiduesModN::new(12).unwrap();
/// assert_eq!(laws::check(&ring, &[0, 1, 5, 8, 11]), Ok(()));
/// ```
pub fn check<R: Ring>(ring: &R, elements: &[R::Element]) -> Result<(), String> {
    elements.iter().try_for_each(|a| check_one(ring, a))?;
    for (a, b) in elements.iter().flat_map(|a| elements.iter().map(move |b| (a, b))) {
        check_two(ring, a, b)?;
        elements.iter().try_for_each(|c| check_three(ring, a, b, c))?;
    }
    check_lists(ring, elements)
}

/// An error with the name of the law and the elements, unless it holds.
fn law<E: std::fmt::Debug>(holds: bool, name: &str, elements: &[&E]) -> Result<(), String> {
    if holds { Ok(()) } else { Err(format!("{name} is wrong for {elements:?}")) }
}

fn check_one<R: Ring>(ring: &R, a: &R::Element) -> Result<(), String> {
    let (zero, one) = (ring.zero(), ring.one());
    law(ring.add(a, &zero) == *a, "a + 0 = a", &[a])?;
    law(ring.mul(a, &one) == *a, "a * 1 = a", &[a])?;
    law(ring.mul(a, &zero) == zero, "a * 0 = 0", &[a])?;
    law(ring.is_zero(&ring.add(a, &ring.negate(a))), "a + -a = 0", &[a])?;
    law(ring.is_zero(a) == (*a == zero) && ring.is_one(a) == (*a == one), "a = 0, a = 1", &[a])?;
    let three = ring.integer(&Integer::from(-3));
    let sum = ring.negate(&ring.add(&ring.add(a, a), a));
    law(ring.mul(a, &three) == sum, "-3 * a = -(a + a + a)", &[a])?;
    law(ring.power(a, 5) == ring.mul(&ring.power(a, 3), &ring.mul(a, a)), "a^5 = a^3 a^2", &[a])?;
    law(ring.power(a, 0) == one, "a^0 = 1", &[a])?;
    let characteristic = ring.integer(&ring.characteristic());
    law(ring.is_zero(&characteristic), "the characteristic is zero", &[a])?;
    // In an infinite ring these numbers would be too long.
    if ring.size().is_zero() { Ok(()) } else { check_long_powers(ring, a) }
}

fn check_long_powers<R: Ring>(ring: &R, a: &R::Element) -> Result<(), String> {
    let exponent = |more: i64| Integer::from(2).power(64) + Integer::from(more);
    let power = |more: i64| ring.power_long(a, &exponent(more), &Limits::none());
    let squares = (0..64).fold(a.clone(), |square, _| ring.mul(&square, &square));
    let product = ring.mul(&squares, &ring.power(a, 5));
    law(power(0) == Ok(squares), "a^(2^64) is 64 squares", &[a])?;
    law(power(5) == Ok(product), "a^(2^64 + 5) = a^(2^64) a^5", &[a])
}

fn check_two<R: Ring>(ring: &R, a: &R::Element, b: &R::Element) -> Result<(), String> {
    let product = ring.mul(a, b);
    law(ring.add(a, b) == ring.add(b, a), "a + b = b + a", &[a, b])?;
    law(product == ring.mul(b, a), "a * b = b * a", &[a, b])?;
    law(ring.sub(a, b) == ring.add(a, &ring.negate(b)), "a - b = a + -b", &[a, b])?;
    if let Ok(quotient) = ring.divide(a, b) {
        law(ring.mul(&quotient, b) == *a, "(a / b) * b = a", &[a, b])?;
    }
    if let Ok(quotient) = ring.divide(&product, b) {
        law(quotient == *a, "(a * b) / b = a", &[a, b])?;
    }
    // Where 0 = 1, there is nothing that can't be divided.
    let is_error = ring.divide(a, &ring.zero()).is_err();
    law(is_error || ring.is_zero(&ring.one()), "a / 0 is an error", &[a])
}

fn check_three<R: Ring>(
    ring: &R,
    a: &R::Element,
    b: &R::Element,
    c: &R::Element,
) -> Result<(), String> {
    let all = [a, b, c];
    let sum = ring.add(&ring.add(a, b), c);
    law(sum == ring.add(a, &ring.add(b, c)), "(a + b) + c = a + (b + c)", &all)?;
    let product = ring.mul(&ring.mul(a, b), c);
    law(product == ring.mul(a, &ring.mul(b, c)), "(a * b) * c = a * (b * c)", &all)?;
    let sum = ring.add(&ring.mul(a, c), &ring.mul(b, c));
    law(ring.mul(&ring.add(a, b), c) == sum, "(a + b) * c = a * c + b * c", &all)?;
    let mut in_place = a.clone();
    ring.add_product(&mut in_place, b, c);
    law(in_place == ring.add(a, &ring.mul(b, c)), "a += b * c", &all)
}

/// Compares the functions for lists with their definition.
fn check_lists<R: Ring>(ring: &R, elements: &[R::Element]) -> Result<(), String> {
    let turned: Vec<_> = elements.iter().rev().cloned().collect();
    let dot = |a: &[R::Element], b: &[R::Element]| {
        a.iter().zip(b).fold(ring.zero(), |sum, (a, b)| ring.add(&sum, &ring.mul(a, b)))
    };
    let all: Vec<_> = elements.iter().collect();
    law(ring.dot(elements, &turned) == dot(elements, &turned), "the dot product", &all)?;
    let count = elements.len().min(5);
    let values = ring.values(&elements[..count], elements, &Limits::none());
    for (x, value) in elements.iter().zip(values.map_err(|error| error.to_string())?) {
        let powers = (0..count).map(|i| ring.power(x, i as u64)).collect::<Vec<_>>();
        law(value == dot(&elements[..count], &powers), "the value of a polynomial", &[x])?;
    }
    check_rows(ring, elements, &turned)?;
    check_products(ring, elements, &turned)?;
    check_quotients(ring, elements)?;
    check_matrices(ring, elements, &turned)
}

fn check_rows<R: Ring>(ring: &R, a: &[R::Element], b: &[R::Element]) -> Result<(), String> {
    for factor in a {
        let (mut sum, mut scaled) = (b.to_vec(), b.to_vec());
        ring.add_multiple(&mut sum, factor, a);
        ring.scale(&mut scaled, factor);
        for i in 0..a.len() {
            let expected = ring.add(&b[i], &ring.mul(factor, &a[i]));
            law(sum[i] == expected, "a multiple of a row", &[factor, &a[i], &b[i]])?;
            law(scaled[i] == ring.mul(&b[i], factor), "a row times a number", &[factor, &b[i]])?;
        }
    }
    Ok(())
}

/// Divides by every beginning of the list with a 1 after it, or with -1.
fn check_quotients<R: Ring>(ring: &R, a: &[R::Element]) -> Result<(), String> {
    let all: Vec<_> = a.iter().collect();
    let units = [ring.one(), ring.negate(&ring.one())];
    for (size, unit) in (0..a.len()).flat_map(|size| units.iter().map(move |unit| (size, unit))) {
        let mut b = a[..size].to_vec();
        b.push(unit.clone());
        let divided = ring.div_polys(a, &b, unit, &Limits::none());
        let [quotient, rest] = divided.map_err(|error| error.to_string())?;
        law(quotient.len() == a.len() - size && rest.len() == size, "a length", &all)?;
        let product = ring.mul_polys(&quotient, &b, &Limits::none());
        let mut sum = product.map_err(|error| error.to_string())?;
        sum.iter_mut().zip(&rest).for_each(|(sum, x)| ring.add_to(sum, x));
        law(sum == a, "quotient * divisor + rest = a", &all)?;
    }
    Ok(())
}

fn check_products<R: Ring>(ring: &R, a: &[R::Element], b: &[R::Element]) -> Result<(), String> {
    let all: Vec<_> = a.iter().collect();
    for count in 0..=a.len() {
        let (a, b) = (&a[..count], &b[..b.len().min(2 * count)]);
        let product = ring.mul_polys(a, b, &Limits::none()).map_err(|error| error.to_string())?;
        for place in 0..product.len() {
            let terms = (0..=place).filter(|&i| i < a.len() && place - i < b.len());
            let sum =
                terms.fold(ring.zero(), |sum, i| ring.add(&sum, &ring.mul(&a[i], &b[place - i])));
            law(product[place] == sum, "a product of polynomials", &all)?;
        }
        law(
            product.len() == (a.len() + b.len()).saturating_sub(1).min(4 * a.len()),
            "a length",
            &all,
        )?;
    }
    check_sums_with_products(ring, a, b)
}

/// Adds products to a list that is shorter, and to one that is longer.
fn check_sums_with_products<R: Ring>(
    ring: &R,
    a: &[R::Element],
    b: &[R::Element],
) -> Result<(), String> {
    let all: Vec<_> = a.iter().collect();
    let sizes = (0..a.len()).flat_map(|m| (0..4).flat_map(move |n| [(m, n, 1), (m, n, a.len())]));
    for (m, n, size) in sizes {
        let (a, c, mut sum) = (&a[..m], &b[..n.min(b.len())], b[..size].to_vec());
        let mut expected = ring.mul_polys(a, c, &Limits::none()).map_err(|x| x.to_string())?;
        expected.resize(expected.len().max(size), ring.zero());
        expected.iter_mut().zip(&sum).for_each(|(x, y)| *x = ring.add(x, y));
        let added = ring.add_poly_product(&mut sum, a, c, &Limits::none());
        added.map_err(|error| error.to_string())?;
        law(sum == expected, "a sum with a product of polynomials", &all)?;
    }
    Ok(())
}

fn check_matrices<R: Ring>(ring: &R, a: &[R::Element], b: &[R::Element]) -> Result<(), String> {
    let middle = a.len() / 3;
    let (a, b) = (&a[..2 * middle], &b[..3 * middle]);
    let product = ring.mul_matrices([2, middle, 3], a, b, &Limits::none());
    let product = product.map_err(|error| error.to_string())?;
    for (place, entry) in product.iter().enumerate() {
        let (i, j) = (place / 3, place % 3);
        let sum = (0..middle).fold(ring.zero(), |sum, k| {
            ring.add(&sum, &ring.mul(&a[i * middle + k], &b[k * 3 + j]))
        });
        law(*entry == sum, "a product of matrices", &[entry, &sum])?;
    }
    law(product.len() == 6, "the shape of a product", &[&product])
}
