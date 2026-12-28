//! What is above and below the fraction line of an expression.

use crate::node::{Expr, Kind};
use sorrel_base::{Limits, Result};
use sorrel_int::Fraction;

impl Expr {
    /// Numerator and denominator, as in SymPy's `fraction`. Nothing is brought to a common denominator.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let (above, below) = Expr::read("x/(2*y**2)", &Limits::none())?.fraction(&Limits::none())?;
    /// assert_eq!([above.to_string(), below.to_string()], ["x", "2*y**2"]);
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn fraction(&self, limits: &Limits) -> Result<(Expr, Expr)> {
        let (number, factors) = self.split_number();
        let mut above = vec![Expr::integer(number.numerator().clone())];
        let mut below = vec![Expr::integer(number.denominator().clone())];
        for factor in factors {
            let (_, exponent) = factor.split_power();
            let is_below = exponent.is_some_and(|exponent| {
                exponent.is_known("negative")
                    || !exponent.is_known("positive")
                        && matches!(exponent.kind(), Kind::Product(_))
                        && exponent.split_number().0.is_negative()
            });
            if is_below {
                below.push(factor.power(&Expr::integer(-1), limits)?);
            } else {
                above.push(factor.clone());
            }
        }
        Ok((Expr::product(&above, limits)?, Expr::product(&below, limits)?))
    }

    /// The number in front of a product, and the rest. For anything else the number is 1.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_expr::Expr;
    /// let (number, rest) = Expr::read("-2*x*y", &Limits::none())?.coefficient_and_rest()?;
    /// assert_eq!((number, rest.to_string()), ((-2).into(), "x*y".to_string()));
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn coefficient_and_rest(&self) -> Result<(Fraction, Expr)> {
        self.number_and_rest()
    }
}
