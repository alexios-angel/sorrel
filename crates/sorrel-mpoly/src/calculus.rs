//! Derivatives and integrals.

use crate::Multivariate;
use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_ring::Ring;

impl<R: Ring> MPolyRing<R> {
    /// The derivative by the variable with this number, or an error if there is no such variable.
    ///
    /// ```
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([2, 1], 5.into()), ([0, 3], 1.into())]).unwrap();
    /// assert_eq!(ring.text(&ring.derivative(&f, 0).unwrap()), "10*x*y");
    /// ```
    pub fn derivative(&self, f: &MPoly<R::Element>, i: usize) -> Result<MPoly<R::Element>> {
        let unit = self.variable_in(f, i)?;
        let mut out = MPoly::with_room(f.words, f.len());
        for ((exponents, c), monomial) in self.terms(f).zip(f.monomials.chunks_exact(f.words)) {
            // Dividing all terms by the same variable leaves them in order.
            if exponents[i] > 0 {
                out.monomials.extend(monomial.iter().zip(&unit).map(|(m, x)| m - x));
                let factor = self.base().integer(&Integer::from(exponents[i]));
                out.coefficients.push(self.base().mul(&factor, c));
            }
        }
        Ok(self.narrow(self.without_zeros(out)))
    }
}

impl<R: Multivariate> MPolyRing<R> {
    /// The polynomial without terms that lack the variable with this number, whose derivative by it is
    /// `f`. It is an error when there is no such variable, or when a coefficient can't be divided by its
    /// new exponent.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{QQ, Ring};
    /// let ring = MPolyRing::new(QQ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([1, 1], 1.into()), ([0, 3], 1.into())]).unwrap();
    /// let integral = ring.integral(&f, 0, &Limits::none()).unwrap();
    /// assert_eq!(ring.text(&integral), "x**2*y/2 + x*y**3");
    /// ```
    pub fn integral(
        &self,
        f: &MPoly<R::Element>,
        i: usize,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let variable = self.generator(i)?;
        let divided = |(exponents, c): (Vec<u64>, &R::Element)| {
            let exponent = self.base().integer(&Integer::from(exponents[i] + 1));
            self.base().divide_within(c, &exponent, limits)
        };
        let coefficients = self.terms(f).map(divided).collect::<Result<_>>()?;
        let divided = MPoly { words: f.words, monomials: f.monomials.clone(), coefficients };
        self.multiply(&variable, &divided, limits)
    }
}
