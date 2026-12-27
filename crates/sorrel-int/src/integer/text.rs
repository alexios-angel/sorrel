//! Integers as text.

use super::arithmetic::unlimited;
use super::{Integer, Small};
use crate::digits::{from_decimal, to_decimal};
use sorrel_base::{Error, Limits, Result};
use std::fmt;
use std::str::FromStr;

impl Integer {
    /// The number in decimal, or an error if a limit was reached.
    pub fn to_text(&self, limits: &Limits) -> Result<String> {
        if let Small(small) = self.0 {
            return Ok(small.to_string());
        }
        self.with_digits(|is_negative, digits| {
            let text = to_decimal(digits, limits)?;
            Ok(if is_negative { format!("-{text}") } else { text })
        })
    }

    /// Reads a decimal number, with a sign if there is one. Nothing else may be in the text.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from_text("-12", &Limits::none()), Ok(Integer::from(-12)));
    /// assert!(Integer::from_text("1 2", &Limits::none()).is_err());
    /// ```
    pub fn from_text(text: &str, limits: &Limits) -> Result<Integer> {
        let places = text.strip_prefix(['-', '+']).unwrap_or(text);
        if places.is_empty() || !places.bytes().all(|c| c.is_ascii_digit()) {
            let start: String = text.chars().take(40).collect();
            return Err(Error::invalid(format!("{start:?} is no integer")));
        }
        if let Ok(small) = text.parse::<i64>() {
            return Ok(Integer(Small(small)));
        }
        let digits = from_decimal(places.as_bytes(), limits)?;
        Ok(Integer::from_digits(text.starts_with('-'), &digits))
    }
}

impl fmt::Display for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = unlimited(self.to_text(&Limits::none()));
        let (is_negative, places) =
            text.strip_prefix('-').map_or((false, &text[..]), |t| (true, t));
        f.pad_integral(!is_negative, "", places)
    }
}

/// As in decimal, since the digits of 64 bits would tell a reader nothing.
impl fmt::Debug for Integer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl FromStr for Integer {
    type Err = Error;
    fn from_str(text: &str) -> Result<Integer> {
        Integer::from_text(text, &Limits::none())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::integers;

    #[test]
    fn both_ways() {
        for x in integers(1, 200) {
            let text = x.to_string();
            assert_eq!(text.parse(), Ok(x.clone()));
            assert_eq!(text.starts_with('-'), x.is_negative());
        }
        assert_eq!("+007".parse(), Ok(Integer::from(7)));
        assert_eq!("-9223372036854775809".parse(), Ok(Integer::from(i64::MIN) - 1));
        assert_eq!(
            format!("{:>5}|{:<5}|{:05}", Integer::from(-12), Integer::from(12), Integer::from(-1)),
            "  -12|12   |-0001"
        );
        for wrong in ["", "-", "+-1", "1.5", " 1", "0x10", "\u{0661}"] {
            assert!(wrong.parse::<Integer>().is_err(), "{wrong:?}");
        }
    }
}
