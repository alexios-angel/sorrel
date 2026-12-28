//! Chinese remainders, for moduli that need not be coprime.

use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;

/// The smallest number that leaves each remainder for its modulus, and the modulus of all the
/// numbers that do, which is the least common multiple. Nothing if the congruences contradict each
/// other, as 1 modulo 2 and 2 modulo 4 do.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let pairs = [(Integer::from(2), Integer::from(3)), (Integer::from(3), Integer::from(5))];
/// let found = sorrel_prime::solve_congruences(&pairs, &Limits::none()).unwrap();
/// assert_eq!(found, Some((Integer::from(8), Integer::from(15))));
/// ```
pub fn solve_congruences(
    pairs: &[(Integer, Integer)],
    limits: &Limits,
) -> Result<Option<(Integer, Integer)>> {
    let mut answer = (Integer::ZERO, Integer::ONE);
    for (remainder, modulus) in pairs {
        if modulus.is_zero() {
            return Err(Error::invalid("a congruence modulo zero"));
        }
        limits.check()?;
        match join(&answer, remainder, &modulus.abs(), limits)? {
            Some(next) => answer = next,
            None => return Ok(None),
        }
    }
    Ok(Some(answer))
}

/// Joins one more congruence to those already solved.
///
/// With x = first modulo step and x = remainder modulo modulus, every x is first + step t, so
/// step t = remainder - first modulo the new modulus. That has solutions when the greatest common
/// divisor of step and modulus divides the difference, and they are one class of the least common
/// multiple of the two moduli.
fn join(
    answer: &(Integer, Integer),
    remainder: &Integer,
    modulus: &Integer,
    limits: &Limits,
) -> Result<Option<(Integer, Integer)>> {
    let (first, step) = answer;
    let difference = remainder - first;
    let common = step.gcd_within(modulus, limits)?;
    let Some(times) = difference.checked_quotient(&common) else {
        return Ok(None);
    };
    let rest = modulus.exact_quotient(&common);
    let whole = step * &rest;
    let shift = match rest.is_one() {
        true => Integer::ZERO,
        false => (times * step.exact_quotient(&common).inverse_mod(&rest)?).div_rem(&rest)?.1,
    };
    Ok(Some(((first + step * shift).div_rem(&whole)?.1, whole)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every pair of remainders below 12 and 18, against a search.
    #[test]
    fn pairs_of_small_moduli() {
        let none = Limits::none();
        for a in 0..12i64 {
            for b in 0..18i64 {
                let pairs =
                    [(Integer::from(a), Integer::from(12)), (Integer::from(b), Integer::from(18))];
                let found = solve_congruences(&pairs, &none).unwrap();
                let wanted = (0..36).find(|x| x % 12 == a && x % 18 == b);
                let answer =
                    found.map(|(x, m)| (x.to_i64().unwrap_or(-1), m.to_i64().unwrap_or(-1)));
                assert_eq!(answer, wanted.map(|x| (x, 36)), "{a} {b}");
            }
        }
    }

    #[test]
    fn many_moduli_and_edges() {
        let none = Limits::none();
        let pairs: Vec<(Integer, Integer)> = [(1, 2), (2, 3), (3, 5), (4, 7), (5, 11)]
            .iter()
            .map(|&(r, m)| (Integer::from(r), Integer::from(m)))
            .collect();
        let (x, m) = solve_congruences(&pairs, &none).unwrap().unwrap();
        assert_eq!(m, Integer::from(2 * 3 * 5 * 7 * 11));
        assert!(pairs.iter().all(|(r, m)| x.div_rem(m).unwrap().1 == *r));
        assert_eq!(solve_congruences(&[], &none).unwrap(), Some((Integer::ZERO, Integer::ONE)));
        let zero = [(Integer::ONE, Integer::ZERO)];
        assert!(solve_congruences(&zero, &none).is_err());
        // A negative remainder is taken modulo its modulus.
        let negative = [(Integer::from(-1), Integer::from(7))];
        assert_eq!(solve_congruences(&negative, &none).unwrap().unwrap().0, Integer::from(6));
    }
}
