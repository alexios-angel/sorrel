//! Powers: whether a number is one, and how often a factor divides.

use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;

/// The base and the exponent of a perfect power, with the largest exponent there is, or nothing if
/// the number is none. A negative number is a power of an odd exponent only.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let power = sorrel_prime::perfect_power(&Integer::from(64), &Limits::none()).unwrap();
/// assert_eq!(power, Some((Integer::from(2), 6)));
/// ```
pub fn perfect_power(n: &Integer, limits: &Limits) -> Result<Option<(Integer, u64)>> {
    let (mut base, mut exponent) = (n.clone(), 1);
    while let Some((root, degree)) = prime_root(&base, limits)? {
        (base, exponent) = (root, exponent * degree);
    }
    Ok(Some((base, exponent)).filter(|&(_, exponent)| exponent > 1))
}

/// A root of a prime degree, if the number is such a power.
fn prime_root(n: &Integer, limits: &Limits) -> Result<Option<(Integer, u64)>> {
    if n.bits() < 2 {
        return Ok(None);
    }
    // A negative number has roots of odd degree only.
    let least = if n.is_negative() { 3 } else { 2 };
    // A base is at least two, so the exponent is at most the bits of the number.
    for degree in crate::Primes::new(least, n.bits() as u64 + 1, limits) {
        let degree = degree?;
        let (root, is_exact) = n.root(degree, limits)?;
        if is_exact {
            return Ok(Some((root, degree)));
        }
    }
    Ok(None)
}

/// How often a factor divides a number, and what is left over. The factor may not be 0, 1 or -1.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let (count, rest) = sorrel_prime::multiplicity(&Integer::from(3), &Integer::from(72)).unwrap();
/// assert_eq!((count, rest), (2, Integer::from(8)));
/// ```
pub fn multiplicity(factor: &Integer, n: &Integer) -> Result<(u64, Integer)> {
    if factor.abs().is_one() || factor.is_zero() {
        return Err(Error::invalid("how often 0, 1 or -1 divides a number"));
    }
    if n.is_zero() {
        return Err(Error::invalid("how often a number divides zero"));
    }
    let mut rest = n.clone();
    let mut count = 0;
    while let Some(quotient) = rest.checked_quotient(factor) {
        (rest, count) = (quotient, count + 1);
    }
    Ok((count, rest))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn powers_of_small_numbers() {
        let none = Limits::none();
        for base in 2i64..30 {
            for exponent in 2..10u64 {
                let n = Integer::from(base).power(exponent);
                let (found, degree) = perfect_power(&n, &none).unwrap().unwrap();
                assert_eq!(found.power(degree), n, "{base}^{exponent}");
                assert!(perfect_power(&found, &none).is_ok_and(|power| power.is_none()));
            }
        }
    }

    #[test]
    fn numbers_that_are_no_powers() {
        let none = Limits::none();
        for n in [-1i64, 0, 1, 2, 3, 5, 6, 7, 12, 1 << 62] {
            let is_power = perfect_power(&Integer::from(n), &none).unwrap().is_some();
            assert_eq!(is_power, n == 1 << 62, "{n}");
        }
        assert_eq!(perfect_power(&Integer::from(-8), &none).unwrap(), Some((Integer::from(-2), 3)));
    }

    #[test]
    fn multiplicity_of_factors() {
        let n = Integer::from(2).power(20) * Integer::from(3).power(5);
        assert_eq!(multiplicity(&Integer::from(2), &n).unwrap().0, 20);
        assert_eq!(multiplicity(&Integer::from(6), &n).unwrap().0, 5);
        assert_eq!(multiplicity(&Integer::from(5), &n).unwrap(), (0, n.clone()));
        assert!(multiplicity(&Integer::ONE, &n).is_err());
        assert!(multiplicity(&Integer::from(2), &Integer::ZERO).is_err());
    }
}
