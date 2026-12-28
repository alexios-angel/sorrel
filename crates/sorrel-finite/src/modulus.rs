//! Polynomials without factors.

use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;
use sorrel_poly::{Coefficients, Poly, PolyDivisor, PolyRing};
use sorrel_ring::{Field, Ring};

/// Whether a polynomial over a finite field has no factors except constants and itself.
///
/// This is proven: over a field with q elements, a polynomial of degree k has no factors if it divides
/// x^(q^k) - x, and has nothing in common with x^(q^(k/r)) - x for each prime r that divides k (Rabin,
/// "Probabilistic algorithms in finite fields", 1980).
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_finite::is_irreducible;
/// use sorrel_poly::PolyRing;
/// use sorrel_ring::PrimeField;
/// let ring = PolyRing::new(PrimeField::new(7).unwrap(), "x");
/// let test = |f: [i64; 3]| is_irreducible(&ring, &ring.from_integers(f), &Limits::none());
/// assert_eq!(test([1, 0, 1]), Ok(true));
/// assert_eq!(test([-1, 0, 1]), Ok(false));
/// ```
pub fn is_irreducible<F: Field + Coefficients>(
    ring: &PolyRing<F>,
    f: &[F::Element],
    limits: &Limits,
) -> Result<bool> {
    let Some(degree) = f.len().checked_sub(1).filter(|&degree| degree > 0) else {
        return Ok(false);
    };
    let (size, x) = (ring.base().size(), ring.generator());
    if size.is_zero() {
        return Err(Error::unsupported("the test for factors over a field without end"));
    }
    let divisor = PolyDivisor::new(ring, f, 2 * f.len(), limits)?;
    let mut power = divisor.remainder(ring, &x, limits)?;
    for step in 1..=degree {
        power = divisor.power(ring, &power, &size, limits)?;
        let difference = ring.sub(&power, &x);
        // The prime factors r of the degree are where degree / r is the step.
        let is_checked = step < degree && degree % step == 0 && is_prime(degree / step);
        if is_checked && ring.gcd(&difference, f, limits)?.len() != 1 {
            return Ok(false);
        }
    }
    let rest = divisor.remainder(ring, &ring.sub(&power, &x), limits)?;
    Ok(ring.is_zero(&rest))
}

/// For the few small numbers that occur here.
fn is_prime(n: usize) -> bool {
    n > 1 && (2..).take_while(|d| d * d <= n).all(|d| !n.is_multiple_of(d))
}

/// The primes that divide a small number.
pub(crate) fn prime_factors(n: u64) -> Vec<u64> {
    (2..=n).filter(|d| n.is_multiple_of(*d) && is_prime(*d as usize)).collect()
}

/// The first polynomial of a degree without factors that passes a test. Its highest coefficient is 1,
/// and the others are below `base`.
pub(crate) fn first_modulus<F: Field + Coefficients>(
    ring: &PolyRing<F>,
    degree: usize,
    base: u64,
    is_good: impl Fn(&Poly<F>) -> Result<bool>,
    limits: &Limits,
) -> Result<Poly<F>> {
    let none = || Error::unsupported(format!("a field of degree {degree} over this one"));
    for number in 1u64.. {
        limits.check()?;
        let mut rest = number;
        let mut digits = vec![0; degree];
        for digit in &mut digits {
            (rest, *digit) = (rest / base, rest % base);
        }
        if rest > 0 {
            return Err(none());
        }
        let f = ring.from_integers(digits.into_iter().chain([1]).map(Integer::from));
        if !ring.base().is_zero(&f[0]) && is_irreducible(ring, &f, limits)? && is_good(&f)? {
            return Ok(f);
        }
    }
    Err(none())
}

/// A polynomial of this degree without factors, always the same one for the same field.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_finite::find_modulus;
/// use sorrel_poly::PolyRing;
/// use sorrel_ring::{PrimeField, Ring};
/// let ring = PolyRing::new(PrimeField::new(101).unwrap(), "x");
/// let f = find_modulus(&ring, 3, &Limits::none()).unwrap();
/// assert_eq!(ring.text(&f), "x**3 + x + 1");
/// ```
pub fn find_modulus<F: Field + Coefficients>(
    ring: &PolyRing<F>,
    degree: usize,
    limits: &Limits,
) -> Result<Poly<F>> {
    if degree == 0 {
        return Err(Error::invalid("the degree of a field has to be at least 1"));
    }
    // Over a large field, coefficients below 16 leave more than enough polynomials to try.
    let base = ring.characteristic().to_u64().map_or(16, |p| p.min(16));
    first_modulus(ring, degree, base, |_| Ok(true), limits)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_ring::{LongPrimeField, PrimeField};

    /// Counts by trying all products, and compares with the test, for all polynomials of a degree.
    fn check(p: u64, degree: u32) {
        let ring = PolyRing::new(PrimeField::new(p).unwrap(), "x");
        let monic = |degree: u32| {
            (0..p.pow(degree)).map(move |n| {
                let digits = (0..degree).map(|i| n / p.pow(i) % p).chain([1]);
                digits.collect::<Vec<u64>>()
            })
        };
        for f in monic(degree) {
            let divides = |g: Vec<u64>| ring.divide(&f, &g).is_ok();
            let has_factor = (1..=degree / 2).any(|d| monic(d).any(divides));
            assert_eq!(
                is_irreducible(&ring, &f, &Limits::none()),
                Ok(!has_factor),
                "{f:?} mod {p}"
            );
        }
    }

    #[test]
    fn agrees_with_trying_all_factors() {
        for (p, degree) in [(2, 1), (2, 4), (2, 6), (2, 8), (3, 4), (3, 6), (5, 3), (7, 2)] {
            check(p, degree);
        }
    }

    #[test]
    fn constants_and_large_primes() {
        let p = Integer::from(2).power(89) - Integer::ONE;
        let ring = PolyRing::new(LongPrimeField::trusting(p).unwrap(), "x");
        let none = Limits::none();
        assert_eq!(is_irreducible(&ring, &[], &none), Ok(false));
        assert_eq!(is_irreducible(&ring, &ring.one(), &none), Ok(false));
        assert!(find_modulus(&ring, 0, &none).is_err());
        let fractions = PolyRing::new(sorrel_ring::QQ, "x");
        assert!(is_irreducible(&fractions, &fractions.generator(), &none).is_err());
        for degree in 1..8 {
            let f = find_modulus(&ring, degree, &none).unwrap();
            assert_eq!((f.len(), is_irreducible(&ring, &f, &none)), (degree + 1, Ok(true)));
        }
    }

    #[test]
    fn factors_of_small_numbers() {
        assert_eq!(prime_factors(1), []);
        assert_eq!(prime_factors(65_535), [3, 5, 17, 257]);
        assert_eq!(prime_factors(65_520), [2, 3, 5, 7, 13]);
    }
}
