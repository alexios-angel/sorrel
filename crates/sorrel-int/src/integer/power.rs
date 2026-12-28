//! Powers.

use super::Integer;
use crate::montgomery::Montgomery;
use sorrel_base::{Error, Limits, Result, Stop, unlimited};
use sorrel_word::Modulus;

impl Integer {
    /// The number to a power. Zero to the power of zero is one.
    ///
    /// This is for powers that fit into memory. [`Integer::power_within`] refuses the others.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(-3).power(3), Integer::from(-27));
    /// ```
    #[must_use]
    pub fn power(&self, exponent: u64) -> Integer {
        unlimited(self.power_within(exponent, &Limits::none()))
    }

    /// The number to a power, or an error if a limit is reached or the answer is too long for the memory.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// assert!(Integer::from(3).power_within(u64::MAX, &Limits::none()).is_err());
    /// assert_eq!(Integer::from(-1).power_within(u64::MAX, &Limits::none()), Ok(Integer::from(-1)));
    /// ```
    pub fn power_within(&self, exponent: u64, limits: &Limits) -> Result<Integer> {
        if exponent == 0 || self.is_one() {
            return Ok(Integer::ONE);
        }
        if self.bits() <= 1 {
            return Ok(if exponent.is_multiple_of(2) { self.abs() } else { self.clone() });
        }
        let bits = (self.bits() as u64).saturating_mul(exponent);
        let bits = usize::try_from(bits).map_err(|_| Error::Stopped(Stop::Memory))?;
        let _room = limits.room(bits / 4)?;
        // Factors of 2 are only a shift.
        let twos = self.trailing_zeros();
        let odd = self >> twos;
        let odd = if twos == 0 {
            self
        } else if self.is_negative() {
            &-odd.abs()
        } else {
            &odd
        };
        let mut power = odd.clone();
        for bit in (0..63 - exponent.leading_zeros()).rev() {
            power = power.multiply(&power, limits)?;
            if exponent >> bit & 1 == 1 {
                power = power.multiply(odd, limits)?;
            }
        }
        if twos == 0 { Ok(power) } else { power.shift_left(twos * exponent as usize, limits) }
    }

    /// The number to a power modulo `n`, between 0 and `n`. A negative exponent needs an inverse.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// let [a, e, n] = [3, 200, 13].map(Integer::from);
    /// assert_eq!(a.power_mod(&e, &n, &Limits::none()), Ok(Integer::from(9)));
    /// ```
    pub fn power_mod(&self, exponent: &Integer, n: &Integer, limits: &Limits) -> Result<Integer> {
        if exponent.is_negative() {
            return self.inverse_mod(n)?.power_mod(&exponent.abs(), n, limits);
        }
        let n = &n.abs();
        let base = self.div_rem_within(n, limits)?.1;
        if let (Some(word), Some(base)) = (n.to_u64(), base.to_u64()) {
            let n = Modulus::new(word)?;
            return Ok(Integer::from(power_mod_word(&n, base, exponent)));
        }
        if n.is_even() {
            power_mod_even(&base, exponent, n, limits)
        } else {
            power_mod_odd(&base, exponent, n, limits)
        }
    }
}

/// One digit of the exponent after the other, the highest first.
fn power_mod_word(n: &Modulus, base: u64, exponent: &Integer) -> u64 {
    exponent.with_digits(|_, digits| {
        digits.iter().rev().fold(n.reduce(1), |power, &digit| {
            let high = n.power(n.power(power, 1 << 32), 1 << 32);
            n.mul(high, n.power(base, digit))
        })
    })
}

/// For n = m * 2^k with an odd m. The powers modulo m and modulo 2^k give the one modulo n.
fn power_mod_even(
    base: &Integer,
    exponent: &Integer,
    n: &Integer,
    limits: &Limits,
) -> Result<Integer> {
    let k = n.trailing_zeros();
    let (odd, two) = (n >> k, Integer::ONE.shift_left(k, limits)?);
    // Shifting down rounds down, so this is never negative.
    let below = |x: &Integer| x - &(&(x >> k) << k);
    let mut low = Integer::ONE;
    for place in (0..exponent.bits()).rev() {
        limits.check()?;
        low = below(&low.multiply(&low, limits)?);
        if exponent.bit(place) {
            low = below(&low.multiply(base, limits)?);
        }
    }
    if odd.is_one() {
        return Ok(low);
    }
    let base = base.div_rem_within(&odd, limits)?.1;
    let high = power_mod_odd(&base, exponent, &odd, limits)?;
    // high + m * t is the same as low modulo 2^k for t = (low - high) / m.
    let steps = (low - &high).multiply(&odd.inverse_mod(&two)?, limits)?;
    Ok(high + odd.multiply(&below(&steps), limits)?)
}

/// With a window that slides over the exponent, so that only odd powers of the base are needed.
fn power_mod_odd(
    base: &Integer,
    exponent: &Integer,
    n: &Integer,
    limits: &Limits,
) -> Result<Integer> {
    let window = match exponent.bits() {
        0..=24 => 2,
        25..=80 => 3,
        81..=240 => 4,
        241..=670 => 5,
        _ => 6,
    };
    let field = Montgomery::new(n, limits)?;
    let odd_powers = odd_powers(&field, base, 1 << (window - 1))?;
    let mut scratch = field.scratch();
    let mut power = field.enter(&Integer::ONE)?;
    let mut left = exponent.bits();
    while left > 0 {
        limits.check()?;
        let (bits, value) = next_window(exponent, left, window);
        for _ in 0..bits {
            field.square(&mut power, &mut scratch)?;
        }
        if value > 0 {
            let copy = power.clone();
            field.mul(&mut power, &copy, &odd_powers[value / 2], &mut scratch)?;
        }
        left -= bits;
    }
    field.leave(&power)
}

/// The powers with the exponents 1, 3, 5 and so on.
fn odd_powers(field: &Montgomery, base: &Integer, count: usize) -> Result<Vec<Vec<u64>>> {
    let mut scratch = field.scratch();
    let mut powers = vec![field.enter(base)?];
    let mut square = powers[0].clone();
    field.square(&mut square, &mut scratch)?;
    for i in 1..count {
        let mut next = vec![0; square.len()];
        field.mul(&mut next, &powers[i - 1], &square, &mut scratch)?;
        powers.push(next);
    }
    Ok(powers)
}

/// How many of the bits below `left` come next, and the number that they make: a zero, or an odd number.
fn next_window(exponent: &Integer, left: usize, window: usize) -> (usize, usize) {
    if !exponent.bit(left - 1) {
        return (1, 0);
    }
    let value = |bits: usize| {
        (1..=bits).fold(0, |value, i| 2 * value + usize::from(exponent.bit(left - i)))
    };
    let bits = window.min(left);
    let zeros = value(bits).trailing_zeros() as usize;
    (bits - zeros, value(bits - zeros))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::integers;

    #[test]
    fn powers() {
        for a in integers(1, 40) {
            let mut slow = Integer::ONE;
            for exponent in 0..20 {
                assert_eq!(a.power(exponent), slow, "{a} ** {exponent}");
                slow *= &a;
            }
        }
        let limits = Limits::none().with_bytes(1000);
        assert!(Integer::from(3).power_within(100_000, &limits).is_err());
    }

    /// One bit of the exponent after the other, with plain divisions.
    fn slow(a: &Integer, exponent: &Integer, n: &Integer) -> Integer {
        let mut power = Integer::ONE.div_rem(n).unwrap().1;
        for place in (0..exponent.bits()).rev() {
            power = (&power * &power).div_rem(n).unwrap().1;
            if exponent.bit(place) {
                power = (power * a).div_rem(n).unwrap().1;
            }
        }
        power
    }

    fn check(a: &Integer, exponent: &Integer, n: &Integer) {
        let power = a.power_mod(exponent, n, &Limits::none()).unwrap();
        assert_eq!(power, slow(a, exponent, n), "{a} ** {exponent} mod {n}");
        if let Ok(inverse) = a.power_mod(&-exponent, n, &Limits::none()) {
            let one = (inverse * power).div_rem(n).unwrap().1;
            assert_eq!(one, slow(a, &Integer::ZERO, n), "{a} ** -{exponent} mod {n}");
        }
    }

    #[test]
    fn powers_mod_n() {
        let (bases, exponents) = (integers(2, 60), integers(3, 60));
        for (i, n) in integers(4, 60).iter().enumerate().filter(|(_, n)| !n.is_zero()) {
            for j in 0..4 {
                let (a, e) = (&bases[(7 * i + j) % 60], &exponents[(11 * i + 5 * j) % 60]);
                check(a, &e.abs(), &n.abs());
            }
        }
        assert!(Integer::ONE.power_mod(&Integer::ONE, &Integer::ZERO, &Limits::none()).is_err());
    }
}
