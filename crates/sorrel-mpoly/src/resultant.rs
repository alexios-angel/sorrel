//! Resultants and subresultants with respect to one variable.
//!
//! The polynomials are lists of coefficients, which are polynomials in the other variables. All divisions
//! are exact (Ducos, "Optimizations of the subresultant algorithm", Journal of Pure and Applied Algebra
//! 145, 2000).

use crate::Multivariate;
use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Limits, Result, Room};
use sorrel_ring::{Domain, Ring};

/// The coefficients of a polynomial in its main variable, from the constant on, without zeros at the end.
type List<E> = Vec<MPoly<E>>;

/// Subresultants from the two polynomials on, each but the first of a lower degree than the one before.
struct Chain<E> {
    lists: Vec<List<E>>,
    /// The last subresultant of all, which is the resultant when the first polynomial has at least the
    /// degree of the second one.
    last: MPoly<E>,
}

impl<R: Domain + Multivariate> MPolyRing<R> {
    /// The resultant with respect to the variable with this number: a polynomial without it that is zero
    /// where both polynomials have a common root, or where both highest coefficients are zero.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// // x^2 + y^2 - 1 and x - y
    /// let terms = [([2, 0], 1.into()), ([0, 2], 1.into()), ([0, 0], (-1).into())];
    /// let circle = ring.from_terms(terms).unwrap();
    /// let line = ring.from_terms([([1, 0], 1.into()), ([0, 1], (-1).into())]).unwrap();
    /// let resultant = ring.resultant(&circle, &line, 0, &Limits::none()).unwrap();
    /// assert_eq!(ring.text(&resultant), "2*y**2 - 1");
    /// ```
    pub fn resultant(
        &self,
        f: &MPoly<R::Element>,
        g: &MPoly<R::Element>,
        i: usize,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let ((a, _of_a), (b, _of_b)) = (self.to_list(f, i, limits)?, self.to_list(g, i, limits)?);
        if a.is_empty() || b.is_empty() {
            return Ok(self.zero());
        }
        // Changing places changes the sign once for each pair of roots.
        let is_odd = a.len() < b.len() && (a.len() - 1) * (b.len() - 1) % 2 == 1;
        let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
        let resultant = self.chain(a, b, limits)?.last;
        Ok(if is_odd { self.negate(&resultant) } else { resultant })
    }

    /// The discriminant with respect to the variable with this number: a polynomial without it that is zero
    /// where the polynomial has a multiple root.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "b", "c"], Order::Lex).unwrap();
    /// let terms = [([2, 0, 0], 1.into()), ([1, 1, 0], 1.into()), ([0, 0, 1], 1.into())];
    /// let f = ring.from_terms(terms).unwrap();
    /// let discriminant = ring.discriminant(&f, 0, &Limits::none()).unwrap();
    /// assert_eq!(ring.text(&discriminant), "b**2 - 4*c");
    /// ```
    pub fn discriminant(
        &self,
        f: &MPoly<R::Element>,
        i: usize,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let parts = self.coefficients_in(f, i)?;
        let Some((degree @ 1.., top)) = parts.first() else { return Ok(self.zero()) };
        let slope = self.derivative(f, i)?;
        let resultant = self.resultant(f, &slope, i, limits)?;
        if resultant.is_empty() {
            return Ok(resultant);
        }
        // The derivative of some polynomials modulo p has a lower degree than it should have.
        let result = match degree - 1 - self.degrees(&slope).map_or(0, |degrees| degrees[i]) {
            0 => self.divide_exactly(&resultant, top, limits)?,
            missing => {
                self.multiply(&resultant, &self.power_within(top, missing - 1, limits)?, limits)?
            }
        };
        Ok(if degree % 4 >= 2 { self.negate(&result) } else { result })
    }

    /// The subresultants with respect to the variable with this number: both polynomials, that of the
    /// higher degree first, and then multiples of the remainders in Euclid's algorithm that need no
    /// fractions. The last one is the greatest common divisor times a factor without this variable.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// // x^2 y + x y and x + y
    /// let f = ring.from_terms([([2, 1], 1.into()), ([1, 1], 1.into())]).unwrap();
    /// let g = ring.from_terms([([1, 0], 1.into()), ([0, 1], 1.into())]).unwrap();
    /// let chain = ring.subresultants(&f, &g, 0, &Limits::none()).unwrap();
    /// let text: Vec<_> = chain.iter().map(|f| ring.text(f)).collect();
    /// assert_eq!(text, ["x**2*y + x*y", "x + y", "y**3 - y**2"]);
    /// ```
    pub fn subresultants(
        &self,
        f: &MPoly<R::Element>,
        g: &MPoly<R::Element>,
        i: usize,
        limits: &Limits,
    ) -> Result<Vec<MPoly<R::Element>>> {
        let ((a, _of_a), (b, _of_b)) = (self.to_list(f, i, limits)?, self.to_list(g, i, limits)?);
        let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
        let lists = match (a.is_empty(), b.is_empty()) {
            (true, _) => Vec::new(),
            (_, true) => vec![a],
            _ => self.chain(a, b, limits)?.lists,
        };
        lists.into_iter().map(|list| self.join_list(list, i, limits)).collect()
    }

    /// The coefficients with respect to a variable as a list.
    fn to_list(
        &self,
        f: &MPoly<R::Element>,
        i: usize,
        limits: &Limits,
    ) -> Result<(List<R::Element>, Room)> {
        let parts = self.coefficients_in(f, i)?;
        let length = parts.first().map_or(0, |(e, _)| usize::try_from(e + 1).unwrap_or(usize::MAX));
        let room = limits.room(length.saturating_mul(size_of::<MPoly<R::Element>>()))?;
        let mut list = vec![self.zero(); length];
        parts.into_iter().for_each(|(e, part)| list[e as usize] = part);
        Ok((list, room))
    }

    /// The polynomial with these coefficients.
    fn join_list(
        &self,
        list: List<R::Element>,
        i: usize,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let x = self.generator(i)?;
        let mut sum = self.zero();
        for c in list.iter().rev() {
            sum = self.add(&self.multiply(&sum, &x, limits)?, c);
        }
        Ok(sum)
    }

    /// All subresultants of two polynomials that aren't 0, the first one with at least the degree of the
    /// second one.
    fn chain(
        &self,
        a: List<R::Element>,
        b: List<R::Element>,
        limits: &Limits,
    ) -> Result<Chain<R::Element>> {
        let power = |f: &MPoly<_>, e: usize| self.power_within(f, e as u64, limits);
        let mut scale = power(&b[b.len() - 1], a.len() - b.len())?;
        if b.len() == 1 {
            return Ok(Chain { lists: vec![a, b], last: scale });
        }
        let mut rest = self.pseudo_remainder(&a, &b, limits)?;
        let mut lists = vec![a, b];
        while let Some(top) = rest.last() {
            let last = &lists[lists.len() - 1];
            let steps = last.len() - rest.len();
            let divisor = self.multiply(&power(&scale, steps)?, &last[last.len() - 1], limits)?;
            scale = self.next_scale(top, &scale, steps, limits)?;
            if rest.len() == 1 {
                lists.push(rest);
                return Ok(Chain { lists, last: scale });
            }
            let after = self.pseudo_remainder(last, &rest, limits)?;
            let after = after.iter().map(|c| self.divide_exactly(c, &divisor, limits));
            let after = after.collect::<Result<_>>()?;
            lists.push(std::mem::replace(&mut rest, after));
        }
        Ok(Chain { lists, last: self.zero() })
    }

    /// The power `steps` of `top` over the power `steps - 1` of `scale`. This is the highest coefficient of
    /// the subresultant whose index is its degree. All powers on the way can be divided, too, so none of
    /// them gets long (Lazard's remark, in Ducos' paper).
    fn next_scale(
        &self,
        top: &MPoly<R::Element>,
        scale: &MPoly<R::Element>,
        steps: usize,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let step = |a: &MPoly<_>, b: &MPoly<_>| {
            self.divide_exactly(&self.multiply(a, b, limits)?, scale, limits)
        };
        let mut result = top.clone();
        for bit in (0..steps.ilog2()).rev() {
            result = step(&result, &result)?;
            if steps >> bit & 1 == 1 {
                result = step(&result, top)?;
            }
        }
        Ok(result)
    }

    /// The remainder of `a`, times the highest coefficient of `b` with the other sign for each step.
    fn pseudo_remainder(
        &self,
        a: &[MPoly<R::Element>],
        b: &[MPoly<R::Element>],
        limits: &Limits,
    ) -> Result<List<R::Element>> {
        let minus = self.negate(&b[b.len() - 1]);
        let combine = |c: &MPoly<_>, top: &MPoly<_>, other: Option<&MPoly<_>>| {
            let product = self.multiply(c, &minus, limits)?;
            let Some(other) = other else { return Ok(product) };
            Ok(self.add(&product, &self.multiply(top, other, limits)?))
        };
        let mut rest = a.to_vec();
        while rest.len() >= b.len()
            && let Some(top) = rest.pop()
        {
            let start = rest.len() + 1 - b.len();
            let others = (0..rest.len()).map(|i| i.checked_sub(start).map(|i| &b[i]));
            let next = rest.iter().zip(others).map(|(c, other)| combine(c, &top, other));
            rest = next.collect::<Result<_>>()?;
        }
        while rest.last().is_some_and(MPoly::is_empty) {
            rest.pop();
        }
        Ok(rest)
    }
}
