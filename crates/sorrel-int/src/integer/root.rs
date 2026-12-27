//! Square roots and other roots.

use super::Integer;
use sorrel_base::{Error, Limits, Result};

impl Integer {
    /// The square root of a number that is not negative, rounded down, and what its square leaves.
    ///
    /// The method is Zimmermann, "Karatsuba square root", 1999: the root of the upper half of the bits, and
    /// one division for the lower half.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// let (root, rest) = Integer::from(17).sqrt_rem(&Limits::none()).unwrap();
    /// assert_eq!((root, rest), (Integer::from(4), Integer::from(1)));
    /// ```
    pub fn sqrt_rem(&self, limits: &Limits) -> Result<(Integer, Integer)> {
        if self.is_negative() {
            return Err(Error::invalid("a negative number has no square root among the integers"));
        }
        if let Some(word) = self.to_u64() {
            let root = word.isqrt();
            return Ok((Integer::from(root), Integer::from(word - root * root)));
        }
        limits.check()?;
        // self = high * 4^quarter + middle * 2^quarter + low, and the root of `high` has a bit more than
        // `quarter` bits.
        let quarter = (self.bits() - 1) / 4;
        let part = |place: usize| &(self >> place) - &(&(self >> (place + quarter)) << quarter);
        let (root, rest) = (self >> (2 * quarter)).sqrt_rem(limits)?;
        let above = (&rest << quarter) + part(quarter);
        let (quotient, left) = above.div_rem_within(&(&root << 1), limits)?;
        let mut root = (&root << quarter) + &quotient;
        let mut rest = (&left << quarter) + part(0) - quotient.multiply(&quotient, limits)?;
        // The quotient is never too small, and at most one too large.
        while rest.is_negative() {
            rest += (&root << 1) - 1;
            root -= 1;
        }
        Ok((root, rest))
    }

    /// The root of a degree, rounded towards zero, and whether it is exact. Negative numbers have roots of
    /// odd degree only.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// let a = Integer::from(-28);
    /// assert_eq!(a.root(3, &Limits::none()), Ok((Integer::from(-3), false)));
    /// assert!(a.root(2, &Limits::none()).is_err());
    /// ```
    pub fn root(&self, degree: u64, limits: &Limits) -> Result<(Integer, bool)> {
        if degree == 0 {
            return Err(Error::invalid("there is no root of degree 0"));
        }
        if self.is_negative() {
            if degree.is_multiple_of(2) {
                return Err(Error::invalid("a negative number has no root of even degree"));
            }
            let (root, is_exact) = self.abs().root(degree, limits)?;
            return Ok((-root, is_exact));
        }
        if self.bits() <= 1 || degree == 1 {
            return Ok((self.clone(), true));
        }
        if self.bits() as u64 <= degree {
            return Ok((Integer::ONE, false));
        }
        if degree == 2 {
            let (root, rest) = self.sqrt_rem(limits)?;
            return Ok((root, rest.is_zero()));
        }
        self.root_by_newton(degree, limits)
    }

    /// Newton's method from above, where it falls until it has reached the answer.
    fn root_by_newton(&self, degree: u64, limits: &Limits) -> Result<(Integer, bool)> {
        let factor = Integer::from(degree - 1);
        let mut root = &Integer::ONE << (self.bits() as u64).div_ceil(degree) as usize;
        loop {
            limits.check()?;
            let power = root.power_within(degree - 1, limits)?;
            let (quotient, rest) = self.div_rem_within(&power, limits)?;
            if quotient >= root {
                return Ok((root.clone(), quotient == root && rest.is_zero()));
            }
            root = (&root * &factor + quotient).div_rem(&Integer::from(degree))?.0;
        }
    }

    /// Whether this is the square of an integer.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert!(Integer::from(49).is_square() && !Integer::from(-49).is_square());
    /// ```
    #[must_use]
    pub fn is_square(&self) -> bool {
        // Most numbers are no squares modulo 64, and that is quick to see.
        let low = self.with_digits(|_, digits| digits.first().map_or(0, |digit| digit % 64));
        let may_be = !self.is_negative() && (0..32).any(|x| x * x % 64 == low);
        may_be && self.sqrt_rem(&Limits::none()).is_ok_and(|(_, rest)| rest.is_zero())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::integers;

    #[test]
    fn square_roots() {
        for a in integers(1, 100).iter().map(Integer::abs) {
            for x in [a.clone(), &a * &a, &a * &a + 1, &a * &a + &a + &a, (&a * &a - 1).abs()] {
                let (root, rest) = x.sqrt_rem(&Limits::none()).unwrap();
                assert_eq!(&root * &root + &rest, x);
                assert!(!rest.is_negative() && rest <= &root + &root, "{x}");
                assert_eq!(x.is_square(), rest.is_zero(), "{x}");
            }
        }
    }

    #[test]
    fn other_roots() {
        for a in integers(2, 60) {
            for degree in [1, 3, 5, 7, 64, 100] {
                let power = a.power(degree);
                let size = if degree % 2 == 0 { a.abs() } else { a.clone() };
                assert_eq!(power.root(degree, &Limits::none()), Ok((size, true)), "{a}, {degree}");
                let (root, _) = a.abs().root(degree, &Limits::none()).unwrap();
                assert!(root.power(degree) <= a.abs() && (root + 1).power(degree) > a.abs());
            }
        }
        assert!(Integer::ONE.root(0, &Limits::none()).is_err());
        assert_eq!(Integer::from(5).root(u64::MAX, &Limits::none()), Ok((Integer::ONE, false)));
    }
}
