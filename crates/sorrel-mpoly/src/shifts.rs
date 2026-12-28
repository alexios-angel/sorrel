//! By which whole numbers one polynomial has to be shifted to get a factor in common with another one.

use crate::divide::Pair;
use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_ring::{Integers, Ring};
use std::collections::BTreeSet;

impl MPolyRing<Integers> {
    /// All whole numbers a from 0 up for which `f(x)` and `g(x + a)` have a common factor that contains x,
    /// the variable with this number. If a polynomial doesn't contain x, that is only 0 by definition.
    ///
    /// Both are factored, and shifts are looked for between each pair of factors (Man and Wright, "Fast
    /// polynomial dispersion computation and its application to indefinite summation", ISSAC 1994).
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::ZZ;
    /// let ring = MPolyRing::new(ZZ, ["x"], Order::Lex).unwrap();
    /// // x (x + 3) = x^2 + 3 x
    /// let f = ring.from_terms([([2], 1.into()), ([1], 3.into())]).unwrap();
    /// let shifts = ring.dispersions(&f, &f, 0, &Limits::none()).unwrap();
    /// assert_eq!(shifts.into_iter().collect::<Vec<_>>(), [0, 3]);
    /// ```
    pub fn dispersions(
        &self,
        f: &MPoly<Integer>,
        g: &MPoly<Integer>,
        i: usize,
        limits: &Limits,
    ) -> Result<BTreeSet<Integer>> {
        let [of_f, of_g] =
            [self.tops_of_factors(f, i, limits)?, self.tops_of_factors(g, i, limits)?];
        if of_f.is_empty() || of_g.is_empty() {
            return Ok(BTreeSet::from([Integer::ZERO]));
        }
        let mut shifts = BTreeSet::new();
        for s in &of_f {
            for t in &of_g {
                shifts.extend(self.shift_between(s, t, i, limits)?);
            }
        }
        Ok(shifts)
    }

    /// The factors with this variable, each with its degree in it and its two highest coefficients.
    fn tops_of_factors(&self, f: &MPoly<Integer>, i: usize, limits: &Limits) -> Result<Vec<Top>> {
        let mut tops = Vec::new();
        for (factor, _) in self.factor(f, limits)?.factors {
            let parts = self.coefficients_in(&factor, i)?;
            let Some((degree @ 1.., highest)) = parts.first() else { continue };
            let second = parts.get(1).filter(|(e, _)| e + 1 == *degree);
            let second = second.map_or_else(|| self.zero(), |(_, c)| c.clone());
            tops.push(Top { degree: *degree, highest: (highest.clone(), second), factor });
        }
        Ok(tops)
    }

    /// The whole number a from 0 up with `s(x) = t(x + a)`, if there is one. Such polynomials have the same
    /// highest coefficient c, and their second ones differ by n*c*a, where n is the degree.
    fn shift_between(
        &self,
        s: &Top,
        t: &Top,
        i: usize,
        limits: &Limits,
    ) -> Result<Option<Integer>> {
        if s.degree != t.degree || s.highest.0 != t.highest.0 {
            return Ok(None);
        }
        let difference = self.sub(&s.highest.1, &t.highest.1);
        let scale = self.integer(&Integer::from(s.degree));
        let scaled = self.multiply(&s.highest.0, &scale, limits)?;
        let (quotient, rest) = self.div_rem(&difference, &scaled, limits)?;
        let is_number = self.total_degree(&quotient).is_none_or(|degree| degree == 0);
        let shift = quotient.coefficients().first().cloned().unwrap_or_default();
        if !rest.is_empty() || !is_number || shift.is_negative() {
            return Ok(None);
        }
        let values = (0..self.variables().len()).map(|k| self.generator(k));
        let mut values = values.collect::<Result<Vec<_>>>()?;
        values[i] = self.add(&values[i], &self.constant(shift.clone()));
        let shifted = self.compose(&t.factor, self, &values, limits)?;
        Ok((shifted == s.factor).then_some(shift))
    }
}

/// A factor with its degree in a variable and its two highest coefficients.
struct Top {
    degree: u64,
    highest: Pair<Integer>,
    factor: MPoly<Integer>,
}
