//! What can be read off the terms: degrees, coefficients and parts.

use crate::order::total;
use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Error, Result};
use sorrel_ring::Ring;
use std::collections::BTreeMap;

impl<R: Ring> MPolyRing<R> {
    /// The largest exponent of each variable, or nothing for the polynomial 0.
    ///
    /// ```
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::ZZ;
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([2, 1], 1.into()), ([0, 3], 1.into())]).unwrap();
    /// assert_eq!(ring.degrees(&f), Some(vec![2, 3]));
    /// assert_eq!(ring.total_degree(&f), Some(3));
    /// ```
    pub fn degrees(&self, f: &MPoly<R::Element>) -> Option<Vec<u64>> {
        self.terms(f).map(|(exponents, _)| exponents).reduce(|mut most, exponents| {
            most.iter_mut().zip(exponents).for_each(|(most, e)| *most = e.max(*most));
            most
        })
    }

    /// The largest sum of all exponents of a term, or nothing for the polynomial 0.
    pub fn total_degree(&self, f: &MPoly<R::Element>) -> Option<u64> {
        self.terms(f).map(|(exponents, _)| total(&exponents)).max()
    }

    /// The coefficient of the monomial with these exponents, or an error if they are too many or too few.
    ///
    /// ```
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::ZZ;
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([2, 1], 5.into()), ([0, 3], 1.into())]).unwrap();
    /// assert_eq!(ring.coefficient(&f, &[2, 1]), Ok(5.into()));
    /// assert_eq!(ring.coefficient(&f, &[1, 1]), Ok(0.into()));
    /// ```
    pub fn coefficient(&self, f: &MPoly<R::Element>, exponents: &[u64]) -> Result<R::Element> {
        let monomial = self.from_terms([(exponents, self.base().one())])?;
        // A monomial with larger exponents than the packing has room for can't be there.
        if monomial.words > f.words || monomial.is_empty() {
            return Ok(self.base().zero());
        }
        let key = self.repacked(&monomial, &self.packing_of(f));
        let (mut low, mut high) = (0, f.len());
        while low < high {
            let middle = low.midpoint(high);
            match f.monomials[middle * f.words..][..f.words] > *key {
                true => low = middle + 1,
                false => high = middle,
            }
        }
        let is_there = f.monomials[low * f.words..].starts_with(&key);
        Ok(if is_there { f.coefficients[low].clone() } else { self.base().zero() })
    }

    /// The polynomial as one in a single variable: the exponents of this variable from the highest one
    /// down, each with its coefficient, which is a polynomial without this variable.
    ///
    /// ```
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let terms = [([2, 1], 5.into()), ([2, 0], 1.into()), ([0, 3], 1.into())];
    /// let parts = ring.coefficients_in(&ring.from_terms(terms).unwrap(), 0).unwrap();
    /// let text: Vec<_> = parts.iter().map(|(e, c)| (*e, ring.text(c))).collect();
    /// assert_eq!(text, [(2, "5*y + 1".to_string()), (0, "y**3".to_string())]);
    /// ```
    pub fn coefficients_in(
        &self,
        f: &MPoly<R::Element>,
        i: usize,
    ) -> Result<Vec<(u64, MPoly<R::Element>)>> {
        self.variable_in(f, i)?;
        Ok(self.group(f, |exponents| exponents[i], &[i])?.into_iter().rev().collect())
    }

    /// The sums of all terms with the same total degree, from the highest degree down.
    ///
    /// ```
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let terms = [([1, 0], 1.into()), ([1, 1], 1.into()), ([0, 2], 1.into())];
    /// let parts = ring.homogeneous_parts(&ring.from_terms(terms).unwrap());
    /// let text: Vec<_> = parts.iter().map(|(degree, f)| (*degree, ring.text(f))).collect();
    /// assert_eq!(text, [(2, "x*y + y**2".to_string()), (1, "x".to_string())]);
    /// ```
    pub fn homogeneous_parts(&self, f: &MPoly<R::Element>) -> Vec<(u64, MPoly<R::Element>)> {
        // No variable is taken out, so none can be missing.
        let parts = self.group(f, total, &[]).unwrap_or_default();
        parts.into_iter().rev().collect()
    }

    /// The sums of all terms with the same key, without these variables, which the key has to tell.
    pub(crate) fn group<K: Ord>(
        &self,
        f: &MPoly<R::Element>,
        key: impl Fn(&[u64]) -> K,
        variables: &[usize],
    ) -> Result<BTreeMap<K, MPoly<R::Element>>> {
        let units = variables.iter().map(|&i| Ok((i, self.variable_in(f, i)?)));
        let units = units.collect::<Result<Vec<_>>>()?;
        let mut parts = BTreeMap::new();
        for ((exponents, c), monomial) in self.terms(f).zip(f.monomials.chunks_exact(f.words)) {
            let part = parts.entry(key(&exponents));
            let part = part.or_insert_with(|| MPoly::with_room(f.words, 0));
            // Dividing terms by the same monomial leaves them in order.
            part.push(monomial, c.clone());
            let start = part.monomials.len() - f.words;
            for (i, unit) in &units {
                let words = part.monomials[start..].iter_mut().zip(unit);
                words.for_each(|(word, x)| *word -= x * exponents[*i]);
            }
        }
        Ok(parts.into_iter().map(|(key, part)| (key, self.narrow(part))).collect())
    }

    /// The exponents of all terms, one term after the other. Without variables there is one zero for each
    /// term.
    pub(crate) fn rows(&self, f: &MPoly<R::Element>) -> Vec<u64> {
        let packing = self.packing_of(f);
        let mut rows = vec![0; f.len() * self.fields()];
        let monomials = f.monomials.chunks_exact(f.words);
        for (row, monomial) in rows.chunks_exact_mut(self.fields()).zip(monomials) {
            packing.unpack(monomial, row);
            self.order().to_exponents(row);
        }
        rows
    }

    /// The same polynomial in this ring, which may have other variables, another order, and other
    /// coefficients. `constant` says what a coefficient stands for here. It is an error when a variable
    /// that the polynomial has isn't there.
    ///
    /// ```
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let small = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let large = MPolyRing::new(ZZ, ["z", "y", "x"], Order::Lex).unwrap();
    /// let f = small.from_terms([([2, 0], 1.into()), ([0, 1], 3.into())]).unwrap();
    /// let g = large.convert(&small, &f, |c| Ok(c.clone())).unwrap();
    /// assert_eq!(large.text(&g), "3*y + x**2");
    /// assert_eq!(small.convert(&large, &g, |c| Ok(c.clone())), Ok(f));
    /// ```
    pub fn convert<S: Ring>(
        &self,
        from: &MPolyRing<S>,
        f: &MPoly<S::Element>,
        constant: impl Fn(&S::Element) -> Result<R::Element>,
    ) -> Result<MPoly<R::Element>> {
        let place = |name| self.variables().iter().position(|other| other == name);
        let places: Vec<Option<usize>> = from.variables().iter().map(place).collect();
        let term = |(old, c): (Vec<u64>, _)| {
            let mut exponents = vec![0; self.variables().len()];
            for ((name, place), e) in from.variables().iter().zip(&places).zip(old) {
                match place {
                    Some(place) => exponents[*place] = e,
                    None if e == 0 => {}
                    None => return Err(Error::invalid(format!("there is no variable {name}"))),
                }
            }
            Ok((exponents, constant(c)?))
        };
        self.from_terms(from.terms(f).map(term).collect::<Result<Vec<_>>>()?)
    }

    /// The words of a variable in the packing of a polynomial, or an error if there is no such variable.
    /// A product with this variable has these words more.
    pub(crate) fn variable_in(&self, f: &MPoly<R::Element>, i: usize) -> Result<Vec<u64>> {
        let mut fields = vec![0; self.fields()];
        *fields[..self.variables().len()].get_mut(i).ok_or_else(|| self.no_variable(i))? = 1;
        self.order().to_fields(&mut fields);
        let mut words = Vec::new();
        self.packing_of(f).pack(&fields, &mut words);
        Ok(words)
    }
}
