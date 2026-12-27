//! Common divisors, inverses and Jacobi symbols.

use super::{Integer, Small};
use crate::digits;
use sorrel_base::{Error, Limits, Result};
use sorrel_word::{Modulus, jacobi};

impl Integer {
    /// The greatest common divisor, which is never negative.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(-12).gcd(&Integer::from(18)), Integer::from(6));
    /// assert_eq!(Integer::ZERO.gcd(&Integer::ZERO), Integer::ZERO);
    /// ```
    #[must_use]
    pub fn gcd(&self, other: &Integer) -> Integer {
        super::arithmetic::unlimited(self.gcd_within(other, &Limits::none()))
    }

    /// The same as `gcd`, but it stops when a limit is reached.
    pub fn gcd_within(&self, other: &Integer, limits: &Limits) -> Result<Integer> {
        if let (Small(a), Small(b)) = (&self.0, &other.0) {
            return Ok(Integer::from(digits::gcd_words(a.unsigned_abs(), b.unsigned_abs())));
        }
        self.with_digits(|_, a| {
            other.with_digits(|_, b| Ok(Integer::from_digits(false, &digits::gcd(a, b, limits)?)))
        })
    }

    /// The least common multiple, which is never negative.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(4).lcm(&Integer::from(-6)), Integer::from(12));
    /// ```
    #[must_use]
    pub fn lcm(&self, other: &Integer) -> Integer {
        if self.is_zero() || other.is_zero() {
            return Integer::ZERO;
        }
        (self.exact_quotient(&self.gcd(other)) * other).abs()
    }

    /// The greatest common divisor g, and an s and a t with g = s * self + t * other.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// let (a, b) = (Integer::from(240), Integer::from(46));
    /// let (g, s, t) = a.extended_gcd(&b, &Limits::none()).unwrap();
    /// assert_eq!(g, Integer::from(2));
    /// assert_eq!(s * a + t * b, g);
    /// ```
    pub fn extended_gcd(
        &self,
        other: &Integer,
        limits: &Limits,
    ) -> Result<(Integer, Integer, Integer)> {
        let sign = |x: &Integer| Integer::from(if x.is_negative() { -1 } else { 1 });
        if self.is_zero() {
            return Ok((other.abs(), Integer::ZERO, sign(other)));
        }
        if other.is_zero() {
            return Ok((self.abs(), sign(self), Integer::ZERO));
        }
        let (g, s) = self.with_digits(|is_negative, a| {
            other.with_digits(|_, b| {
                let (g, sign, s) = digits::cofactors(a, b, limits)?;
                let s = Integer::from_digits(sign != is_negative, &s);
                Ok((Integer::from_digits(false, &g), s))
            })
        })?;
        let t = (&g - &s * self).exact_quotient(other);
        Ok((g, s, t))
    }

    /// The inverse modulo `n`, between 0 and `n`, or an error if there is none.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(3).inverse_mod(&Integer::from(7)), Ok(Integer::from(5)));
    /// assert!(Integer::from(3).inverse_mod(&Integer::from(6)).is_err());
    /// ```
    pub fn inverse_mod(&self, n: &Integer) -> Result<Integer> {
        if n.is_zero() {
            return Err(Error::DivisionByZero);
        }
        let n = &n.abs();
        let a = self.div_rem(n)?.1;
        if let Some(word) = n.to_u64() {
            return Ok(Integer::from(Modulus::new(word)?.inverse(a.to_u64().unwrap_or(0))?));
        }
        let (g, s, _) = a.extended_gcd(n, &Limits::none())?;
        if !g.is_one() {
            return Err(match a.is_zero() {
                true => Error::DivisionByZero,
                false => Error::NotInvertible(format!("{a} has no inverse modulo {n}")),
            });
        }
        Ok(if s.is_negative() { s + n } else { s })
    }

    /// The Jacobi symbol (self / n) for an odd, positive `n`.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(2).jacobi(&Integer::from(7)), Ok(1));
    /// assert_eq!(Integer::from(3).jacobi(&Integer::from(7)), Ok(-1));
    /// ```
    pub fn jacobi(&self, n: &Integer) -> Result<i32> {
        if n.is_even() || n.is_negative() {
            return Err(Error::invalid("the lower number of a Jacobi symbol has to be odd"));
        }
        let mut n = n.clone();
        let mut a = self.div_rem(&n)?.1;
        let mut sign = 1;
        loop {
            if let (Some(a), Some(n)) = (a.to_u64(), n.to_u64()) {
                return Ok(sign * jacobi(a, n));
            }
            if a.is_zero() {
                return Ok(0);
            }
            // Factors of 2 come out with (2 / n), and then the two change places (Gauss).
            let twos = a.trailing_zeros();
            a = &a >> twos;
            let low = |x: &Integer| x.with_digits(|_, digits| digits[0] % 8);
            let (p, q) = (low(&a), low(&n));
            if (twos % 2 == 1 && (q == 3 || q == 5)) != (p % 4 == 3 && q % 4 == 3) {
                sign = -sign;
            }
            let rest = n.div_rem(&a)?.1;
            n = std::mem::replace(&mut a, rest);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::integers;

    fn check_cofactors(a: &Integer, b: &Integer) {
        let (g, s, t) = a.extended_gcd(b, &Limits::none()).unwrap();
        assert_eq!(g, a.gcd(b));
        assert_eq!(&s * a + &t * b, g, "{a}, {b}");
        assert_eq!(a.lcm(b) * &g, (a * b).abs());
        if !g.is_zero() {
            assert!(a.checked_quotient(&g).is_some() && b.checked_quotient(&g).is_some());
        }
    }

    #[test]
    fn cofactors() {
        for a in integers(1, 60) {
            integers(2, 60).iter().for_each(|b| check_cofactors(&a, b));
        }
    }

    #[test]
    fn inverses() {
        for n in integers(3, 60).iter().filter(|n| n.bits() > 1) {
            for a in integers(4, 40) {
                match a.inverse_mod(n) {
                    Ok(b) => assert_eq!((&a * &b - 1).div_rem(n).unwrap().1, Integer::ZERO),
                    Err(_) => assert!(!a.gcd(n).is_one(), "{a} mod {n}"),
                }
            }
        }
    }

    #[test]
    fn jacobi_symbols() {
        let odd: Vec<Integer> = integers(5, 60).iter().map(|n| (&n.abs() << 1) + 1).collect();
        for n in &odd {
            for (a, b) in integers(6, 30).iter().zip(&integers(7, 30)) {
                let symbol = |x: &Integer| x.jacobi(n).unwrap();
                assert_eq!(symbol(a) * symbol(b), symbol(&(a * b)));
                assert_eq!(symbol(&(a + n)), symbol(a));
                assert_eq!(symbol(a) == 0, !a.gcd(n).is_one(), "({a} / {n})");
            }
            // (2 / n) and (-1 / n) depend on n modulo 8 only.
            let eight = n.modulo_word(&Modulus::new(8).unwrap());
            assert_eq!(
                Integer::from(2).jacobi(n),
                Ok(if eight == 1 || eight == 7 { 1 } else { -1 })
            );
            assert_eq!(Integer::from(-1).jacobi(n), Ok(if eight % 4 == 1 { 1 } else { -1 }));
        }
        assert!(Integer::ONE.jacobi(&Integer::from(4)).is_err());
    }
}
