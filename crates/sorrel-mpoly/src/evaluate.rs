//! Values, and other polynomials in the places of variables.

use crate::Multivariate;
use crate::order::Order;
use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Error, Limits, Result};
use sorrel_ring::Ring;
use std::collections::BTreeMap;

impl<R: Ring> MPolyRing<R> {
    /// The polynomial with numbers in the places of some variables. It is still one of this ring. When a
    /// variable comes twice, its first number counts.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([2, 1], 5.into()), ([0, 3], 1.into())]).unwrap();
    /// let g = ring.evaluate(&f, &[(0, 3.into())], &Limits::none()).unwrap();
    /// assert_eq!(ring.text(&g), "y**3 + 45*y");
    /// ```
    pub fn evaluate(
        &self,
        f: &MPoly<R::Element>,
        values: &[(usize, R::Element)],
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let mut out = f.clone();
        for (i, value) in values {
            let unit = self.variable_in(f, *i)?;
            let exponents: Vec<u64> =
                self.terms(&out).map(|(exponents, _)| exponents[*i]).collect();
            let powers = self.powers(value, &exponents, limits)?;
            let monomials = out.monomials.chunks_exact_mut(f.words);
            for ((monomial, c), e) in monomials.zip(&mut out.coefficients).zip(exponents) {
                monomial.iter_mut().zip(&unit).for_each(|(m, x)| *m -= x * e);
                *c = self.base().mul_within(c, &powers[&e], limits)?;
            }
        }
        Ok(self.collect(self.packing_of(f), &out.monomials, out.coefficients))
    }

    /// The powers of a number with all these exponents.
    fn powers(
        &self,
        value: &R::Element,
        exponents: &[u64],
        limits: &Limits,
    ) -> Result<BTreeMap<u64, R::Element>> {
        let mut powers: BTreeMap<_, _> =
            exponents.iter().map(|&e| (e, self.base().zero())).collect();
        let (mut last, mut power) = (0, self.base().one());
        for (&e, place) in &mut powers {
            let step = self.base().power_within(value, e - last, limits)?;
            power = self.base().mul_within(&power, &step, limits)?;
            place.clone_from(&power);
            last = e;
        }
        Ok(powers)
    }

    /// What the polynomial stands for when each variable stands for an element of some other ring, such as
    /// a fraction, or a polynomial. `constant` says what a coefficient stands for there.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Fraction;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{QQ, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([2, 0], 1.into()), ([0, 1], 1.into())]).unwrap();
    /// let half = Fraction::new(1, 2).unwrap();
    /// let constant = |c: &sorrel_int::Integer| Fraction::from(c.clone());
    /// let value = ring.value_in(&f, &QQ, &[half.clone(), half], constant, &Limits::none());
    /// assert_eq!(value, Fraction::new(3, 4));
    /// ```
    pub fn value_in<S: Ring>(
        &self,
        f: &MPoly<R::Element>,
        ring: &S,
        values: &[S::Element],
        constant: impl Fn(&R::Element) -> S::Element,
        limits: &Limits,
    ) -> Result<S::Element> {
        if values.len() != self.variables().len() {
            let counts = [values.len(), self.variables().len()];
            let why = format!("there are {} values for {} variables", counts[0], counts[1]);
            return Err(Error::invalid(why));
        }
        let mut terms: Vec<_> = self.terms(f).collect();
        if self.order() != Order::Lex {
            terms.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        }
        let mut sums = vec![ring.zero(); values.len()];
        let horner = Horner { ring, values, limits };
        for (i, (exponents, c)) in terms.iter().enumerate() {
            let next = terms.get(i + 1).map(|(exponents, _)| &exponents[..]);
            let sum = horner.add(&mut sums, exponents, constant(c), next)?;
            if next.is_none() {
                return Ok(sum);
            }
        }
        Ok(ring.zero())
    }

    /// The value when each variable stands for a number.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::ZZ;
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([2, 1], 5.into()), ([0, 3], 1.into())]).unwrap();
    /// assert_eq!(ring.value(&f, &[3.into(), 2.into()], &Limits::none()), Ok(98.into()));
    /// ```
    pub fn value(
        &self,
        f: &MPoly<R::Element>,
        values: &[R::Element],
        limits: &Limits,
    ) -> Result<R::Element> {
        self.value_in(f, self.base(), values, Clone::clone, limits)
    }
}

impl<R: Multivariate> MPolyRing<R> {
    /// The polynomial with other polynomials in the places of its variables, all at once.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// let f = ring.sub(&ring.mul(&x, &x), &y);
    /// let g = ring.compose(&f, &ring, &[ring.add(&x, &y), x], &Limits::none()).unwrap();
    /// assert_eq!(ring.text(&g), "x**2 + 2*x*y - x + y**2");
    /// ```
    pub fn compose(
        &self,
        f: &MPoly<R::Element>,
        into: &MPolyRing<R>,
        values: &[MPoly<R::Element>],
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        self.value_in(f, into, values, |c| into.constant(c.clone()), limits)
    }
}

/// Horner's rule for several variables: the coefficients of the first variable's powers are polynomials in
/// the others, and get their values in the same way.
struct Horner<'a, S: Ring> {
    ring: &'a S,
    values: &'a [S::Element],
    limits: &'a Limits,
}

impl<S: Ring> Horner<'_, S> {
    /// Adds a term, where the terms come in the order lex, from the highest one down.
    ///
    /// `sums[k]` belongs to the terms so far that have the same exponents as this one in all variables
    /// before the one with the number k, and higher ones in this. Without a next term, this gives the sum
    /// of everything.
    fn add(
        &self,
        sums: &mut [S::Element],
        exponents: &[u64],
        mut sum: S::Element,
        next: Option<&[u64]>,
    ) -> Result<S::Element> {
        let first = next.map(|next| exponents.iter().zip(next).take_while(|(a, b)| a == b).count());
        for k in (first.unwrap_or(0)..exponents.len()).rev() {
            let above = std::mem::replace(&mut sums[k], self.ring.zero());
            sum = self.ring.add(&above, &sum);
            // In the variable that differs, the next term has a lower exponent.
            let is_first = first == Some(k);
            let steps = exponents[k] - next.filter(|_| is_first).map_or(0, |next| next[k]);
            sum = self.times_power(sum, k, steps)?;
            if is_first {
                sums[k] = std::mem::replace(&mut sum, self.ring.zero());
            }
        }
        Ok(sum)
    }

    /// The product of a sum and a power of the value of one variable.
    fn times_power(&self, sum: S::Element, k: usize, steps: u64) -> Result<S::Element> {
        let value = &self.values[k];
        match steps {
            0 => Ok(sum),
            1 => self.ring.mul_within(&sum, value, self.limits),
            _ => {
                let power = self.ring.power_within(value, steps, self.limits)?;
                self.ring.mul_within(&sum, &power, self.limits)
            }
        }
    }
}
