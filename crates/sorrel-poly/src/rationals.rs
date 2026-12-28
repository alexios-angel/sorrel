//! What is only right in characteristic 0: decompositions, Sturm's chain, and factorial factors.

use crate::ring::{Poly, PolyRing};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::{Integers, QQ, Rationals, Ring, common_denominator};

/// An outer and an inner polynomial.
type Split = Option<[Poly<Rationals>; 2]>;

impl PolyRing<Rationals> {
    /// Polynomials f1, f2, ..., fk with `f = f1(f2(...fk(x)))`, none of which can be taken apart again.
    /// All but the first one have the highest coefficient 1 and no constant term.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::{QQ, Ring};
    /// let ring = PolyRing::new(QQ, "x");
    /// // (x^2 + x)^2 - (x^2 + x) - 1
    /// let f = ring.from_integers([-1, -1, 0, 2, 1]);
    /// let parts = ring.decompose(&f, &Limits::none()).unwrap();
    /// let texts: Vec<_> = parts.iter().map(|f| ring.text(f)).collect();
    /// assert_eq!(texts, ["x**2 - x - 1", "x**2 + x"]);
    /// ```
    pub fn decompose(&self, f: &[Fraction], limits: &Limits) -> Result<Vec<Poly<Rationals>>> {
        let (mut outer, mut inner) = (f.to_vec(), Vec::new());
        while let Some([g, h]) = self.split(&outer, limits)? {
            outer = g;
            inner.push(h);
        }
        inner.push(outer);
        inner.reverse();
        Ok(inner)
    }

    /// The split whose inner polynomial has the lowest degree above 1 (Kozen and Landau, "Polynomial
    /// decomposition algorithms", Journal of Symbolic Computation 7, 1989).
    fn split(&self, f: &[Fraction], limits: &Limits) -> Result<Split> {
        let degree = f.len().saturating_sub(1);
        for inner in (2..degree).filter(|&inner| degree.is_multiple_of(inner)) {
            limits.check()?;
            let h = inner_part(f, inner)?;
            if let Some(g) = self.outer_part(f, &h, limits)? {
                return Ok(Some([g, h]));
            }
        }
        Ok(None)
    }

    /// The g with `f = g(h)`, if there is one: f is written in powers of h, and its digits have to be numbers.
    fn outer_part(
        &self,
        f: &[Fraction],
        h: &[Fraction],
        limits: &Limits,
    ) -> Result<Option<Poly<Rationals>>> {
        let (mut outer, mut rest) = (Vec::new(), f.to_vec());
        while !rest.is_empty() {
            let (quotient, digit) = self.div_rem_by_unit(&rest, h, limits)?;
            if digit.len() > 1 {
                return Ok(None);
            }
            outer.push(digit.into_iter().next().unwrap_or(Fraction::ZERO));
            rest = quotient;
        }
        Ok(Some(outer))
    }

    /// Sturm's chain: the polynomial without multiple roots, its derivative, and then the remainder of the
    /// two before with the other sign, for as long as it isn't 0. An interval has as many roots as there
    /// are fewer changes of sign in the chain at its end than at its start.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::{QQ, Ring};
    /// let ring = PolyRing::new(QQ, "x");
    /// let chain = ring.sturm(&ring.from_integers([-1, 0, 1]), &Limits::none()).unwrap();
    /// let texts: Vec<_> = chain.iter().map(|f| ring.text(f)).collect();
    /// assert_eq!(texts, ["x**2 - 1", "2*x", "1"]);
    /// ```
    pub fn sturm(&self, f: &[Fraction], limits: &Limits) -> Result<Vec<Poly<Rationals>>> {
        if f.is_empty() {
            return Ok(vec![Vec::new()]);
        }
        let common = self.gcd(f, &self.derivative(f), limits)?;
        let first = self.monic(&self.divide_exactly(f, &common, limits)?);
        let slope = self.derivative(&first);
        let mut chain = vec![first, slope];
        while let [.., a, b] = chain.as_slice()
            && !b.is_empty()
        {
            let (_, rest) = self.div_rem_by_unit(a, b, limits)?;
            chain.push(self.negate(&rest));
        }
        chain.pop();
        Ok(chain)
    }

    /// The polynomial with the highest coefficient 1 as a product of falling powers: for each part p with
    /// its number k there is the factor `p(x) p(x - 1) ... p(x - k + 1)`, with k as large as it can be
    /// (Paule, "Greatest factorial factorization and symbolic summation", Journal of Symbolic Computation
    /// 20, 1995).
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::QQ;
    /// let ring = PolyRing::new(QQ, "x");
    /// // x times (x + 2) (x + 1) x (x - 1)
    /// let f = ring.from_integers([0, 0, -2, -1, 2, 1]);
    /// let parts = ring.factorial_factors(&f, &Limits::none()).unwrap();
    /// assert_eq!(parts, [(ring.from_integers([0, 1]), 1), (ring.from_integers([2, 1]), 4)]);
    /// ```
    pub fn factorial_factors(
        &self,
        f: &[Fraction],
        limits: &Limits,
    ) -> Result<Vec<(Poly<Rationals>, usize)>> {
        if f.is_empty() {
            return Err(Error::invalid("0 is no product of falling powers"));
        }
        // What p and p(x + 1) have in common has every falling power once less.
        let (mut levels, mut common) = (Vec::new(), self.monic(f));
        while common.len() > 1 {
            let next = self.gcd(&common, &self.shift(&common, &Fraction::ONE, limits)?, limits)?;
            levels.push(std::mem::replace(&mut common, next));
        }
        let mut parts: Vec<(Poly<Rationals>, usize)> = Vec::new();
        for level in levels.into_iter().rev() {
            for (part, count) in &mut parts {
                let back = -Fraction::from(Integer::from(*count));
                common = self.multiply(&common, &self.shift(part, &back, limits)?, limits)?;
                *count += 1;
            }
            let rest = self.divide_exactly(&level, &common, limits)?;
            if rest.len() > 1 {
                parts.insert(0, (rest, 1));
            }
            common = level;
        }
        Ok(parts)
    }
}

/// The only inner polynomial of this degree that f can have, if its highest coefficient is 1 and its constant
/// term is 0. It depends on the highest coefficients of f alone: they are those of its power, up to a factor.
/// So this takes a root of a power series, with the recurrence that Knuth gives for powers ("The Art of
/// Computer Programming", volume 2, 1997, on power series).
fn inner_part(f: &[Fraction], inner: usize) -> Result<Poly<Rationals>> {
    let (degree, top) = (f.len() - 1, &f[f.len() - 1]);
    let outer = degree / inner;
    let whole = |n: usize| Fraction::from(Integer::from(n));
    let mut h = vec![Fraction::ZERO; inner + 1];
    h[inner] = Fraction::ONE;
    for i in 1..inner {
        let term = |j: usize| {
            let factor = &whole(i) - &whole((outer + 1) * j);
            &(&factor * &f[degree + j - i]) * &h[inner - j]
        };
        let sum = (0..i).map(term).fold(Fraction::ZERO, |sum, term| &sum + &term);
        h[inner - i] = sum.divide(&(&whole(i * outer) * top))?;
    }
    Ok(h)
}

impl PolyRing<Integers> {
    /// The same as over the fractions, with integers: all parts but the first one have no constant term and
    /// no common factor in their coefficients. Then the first one has integer coefficients, too, by Gauss'
    /// lemma.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = PolyRing::new(ZZ, "x");
    /// // (2 x^2 + x)^2 + 3
    /// let f = ring.from_integers([3, 0, 1, 4, 4]);
    /// let parts = ring.decompose(&f, &Limits::none()).unwrap();
    /// let texts: Vec<_> = parts.iter().map(|f| ring.text(f)).collect();
    /// assert_eq!(texts, ["x**2 + 3", "2*x**2 + x"]);
    /// ```
    pub fn decompose(&self, f: &[Integer], limits: &Limits) -> Result<Vec<Poly<Integers>>> {
        let ring = PolyRing::new(QQ, self.variable());
        let (mut outer, mut inner) = (f.to_vec(), Vec::new());
        loop {
            let fractions: Vec<_> = outer.iter().cloned().map(Fraction::from).collect();
            let Some([g, h]) = ring.split(&fractions, limits)? else { break };
            let (whole, below) = common_denominator(&h);
            outer = with_scaled_variable(&g, &Fraction::new(Integer::ONE, below)?)?;
            inner.push(whole);
        }
        inner.push(outer);
        inner.reverse();
        Ok(inner)
    }
}

/// `g(a * x)`, which has to have integer coefficients.
fn with_scaled_variable(g: &[Fraction], a: &Fraction) -> Result<Vec<Integer>> {
    let mut power = Fraction::ONE;
    let mut scaled = Vec::with_capacity(g.len());
    for c in g {
        let coefficient = (&power * c).to_integer().cloned();
        scaled.push(coefficient.ok_or_else(|| Error::invalid("a coefficient isn't an integer"))?);
        power = &power * a;
    }
    Ok(scaled)
}
