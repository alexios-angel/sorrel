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
/// let (three, n) = (Integer::from(3), Integer::from(72));
/// let (count, rest) = sorrel_prime::multiplicity(&three, &n, &Limits::none()).unwrap();
/// assert_eq!((count, rest), (2, Integer::from(8)));
/// ```
pub fn multiplicity(factor: &Integer, n: &Integer, limits: &Limits) -> Result<(u64, Integer)> {
    if factor.abs().is_one() || factor.is_zero() {
        return Err(Error::invalid("how often 0, 1 or -1 divides a number"));
    }
    if n.is_zero() {
        return Err(Error::invalid("how often a number divides zero"));
    }
    // The factor, its square, the square of that and so on are divided out, which takes few steps
    // even for a long number. When one doesn't divide any more, each of the earlier ones can divide
    // at most once.
    let (mut rest, mut count) = (n.clone(), 0);
    let mut squares = vec![factor.clone()];
    while let Some(quotient) = rest.checked_quotient(&squares[squares.len() - 1]) {
        limits.check()?;
        (rest, count) = (quotient, count + (1 << (squares.len() - 1)));
        let last = &squares[squares.len() - 1];
        squares.push(last * last);
    }
    for (place, square) in squares.iter().enumerate().rev().skip(1) {
        limits.check()?;
        if let Some(quotient) = rest.checked_quotient(square) {
            (rest, count) = (quotient, count + (1 << place));
        }
    }
    Ok((count, rest))
}

/// How often a factor above 1 divides the product of the numbers from 1 to n, without that product.
///
/// A prime p divides it as often as there are multiples of p, of p^2 and so on up to n (Legendre,
/// 1808). A factor with p^e takes e of them each time, and the prime with the fewest decides.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// // 25! ends with 6 zeros.
/// let (ten, n) = (Integer::from(10), Integer::from(25));
/// let zeros = sorrel_prime::multiplicity_in_factorial(&ten, &n, &Limits::none()).unwrap();
/// assert_eq!(zeros, Integer::from(6));
/// ```
pub fn multiplicity_in_factorial(
    factor: &Integer,
    n: &Integer,
    limits: &Limits,
) -> Result<Integer> {
    if *factor <= 1 {
        return Err(Error::invalid("how often a number below 2 divides a factorial"));
    }
    if n.is_negative() {
        return Err(Error::invalid("the factorial of a negative number"));
    }
    let mut fewest: Option<Integer> = None;
    for (prime, exponent) in crate::factor(factor, limits)? {
        let (mut multiples, mut count) = (n.div_rem(&prime)?.0, Integer::ZERO);
        while !multiples.is_zero() {
            limits.check()?;
            count += &multiples;
            multiples = multiples.div_rem(&prime)?.0;
        }
        let times = count.div_rem(&Integer::from(exponent))?.0;
        fewest = Some(fewest.map_or(times.clone(), |fewest| fewest.min(times)));
    }
    Ok(fewest.unwrap_or(Integer::ZERO))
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
        let none = Limits::none();
        for times in 0..40u64 {
            let n = Integer::from(3).power(times) * 1001;
            let found = multiplicity(&Integer::from(3), &n, &none).unwrap();
            assert_eq!(found, (times, Integer::from(1001)));
        }
        let n = Integer::from(2).power(20) * Integer::from(3).power(5);
        assert_eq!(multiplicity(&Integer::from(6), &n, &none).unwrap().0, 5);
        assert_eq!(multiplicity(&Integer::from(-6), &-n.clone(), &none).unwrap().0, 5);
        assert_eq!(multiplicity(&Integer::from(5), &n, &none).unwrap(), (0, n.clone()));
        assert!(multiplicity(&Integer::ONE, &n, &none).is_err());
        assert!(multiplicity(&Integer::from(2), &Integer::ZERO, &none).is_err());
    }

    /// The factorials themselves, divided as often as it goes.
    #[test]
    fn multiplicity_in_small_factorials() {
        let none = Limits::none();
        let mut factorial = Integer::ONE;
        for n in 0i64..60 {
            factorial = if n > 0 { factorial * n } else { factorial };
            for factor in (2i64..80).map(Integer::from) {
                let found = multiplicity_in_factorial(&factor, &Integer::from(n), &none);
                let wanted = multiplicity(&factor, &factorial, &none).unwrap().0;
                assert_eq!(found.unwrap(), Integer::from(wanted), "{factor} in {n}!");
            }
        }
        for (factor, n) in [(1, 5), (0, 5), (2, -1)].map(|(p, n): (i64, i64)| (p.into(), n.into()))
        {
            assert!(multiplicity_in_factorial(&factor, &n, &none).is_err());
        }
    }
}
