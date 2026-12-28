//! Values at many points, and polynomials from their values.
//!
//! Both use a tree of products (Fiduccia 1972; von zur Gathen and Gerhard, "Modern Computer Algebra",
//! third edition, 2013, on evaluation at many points).

use crate::divide::PolyDivisor;
use crate::ring::{Poly, PolyRing};
use sorrel_base::{Error, Limits, Result};
use sorrel_ring::{Field, Ring};

/// For this many points, their products aren't worth the effort.
const FEW: usize = 64;

/// The products of all `x - point`, first for groups of points, then for two groups at a time.
struct Tree<R: Ring> {
    /// The first level has the groups themselves, and the last one a single product.
    levels: Vec<Vec<Poly<R>>>,
}

impl<R: Ring> Tree<R> {
    fn new(ring: &PolyRing<R>, points: &[R::Element], limits: &Limits) -> Result<Tree<R>> {
        let product = |group: &[R::Element]| ring.from_roots(group, limits);
        let first: Vec<_> = points.chunks(FEW).map(product).collect::<Result<_>>()?;
        let mut levels = vec![first];
        while let Some(last) = levels.last().filter(|last| last.len() > 1) {
            let pair = |pair: &[Poly<R>]| match pair {
                [a, b] => ring.multiply(a, b, limits),
                _ => Ok(pair.concat()),
            };
            let next = last.chunks(2).map(pair).collect::<Result<_>>()?;
            levels.push(next);
        }
        Ok(Tree { levels })
    }

    /// The remainders of a polynomial modulo the product of each group.
    fn remainders(
        &self,
        ring: &PolyRing<R>,
        f: &[R::Element],
        limits: &Limits,
    ) -> Result<Vec<Poly<R>>> {
        let mut rests = vec![f.to_vec()];
        for level in self.levels.iter().rev() {
            let mut next = Vec::with_capacity(level.len());
            for (i, product) in level.iter().enumerate() {
                // On the highest level there is one product, and it meets the polynomial itself.
                let above = &rests[if level.len() == 1 { 0 } else { i / 2 }];
                let divisor = PolyDivisor::new(ring, product, above.len(), limits)?;
                next.push(divisor.remainder(ring, above, limits)?);
            }
            rests = next;
        }
        Ok(rests)
    }
}

impl<R: Ring> PolyRing<R> {
    /// The product of all `x - root`.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::ZZ;
    /// let ring = PolyRing::new(ZZ, "x");
    /// let roots = [1, 2].map(Integer::from);
    /// assert_eq!(ring.from_roots(&roots, &Limits::none()), Ok(ring.from_integers([2, -3, 1])));
    /// ```
    #[allow(clippy::wrong_self_convention)] // The ring is needed to multiply.
    pub fn from_roots(&self, roots: &[R::Element], limits: &Limits) -> Result<Poly<R>> {
        let base = self.base();
        if roots.len() > 16 {
            let (a, b) = roots.split_at(roots.len() / 2);
            return self.multiply(
                &self.from_roots(a, limits)?,
                &self.from_roots(b, limits)?,
                limits,
            );
        }
        let mut product = vec![base.one()];
        for root in roots {
            // x * product - root * product
            let minus = base.negate(root);
            let mut next = vec![base.zero()];
            next.extend_from_slice(&product);
            base.add_multiple(&mut next, &minus, &product);
            product = next;
        }
        Ok(product)
    }

    /// The values at many points at once, which is much faster than one after the other.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::PrimeField;
    /// let ring = PolyRing::new(PrimeField::new(7).unwrap(), "x");
    /// assert_eq!(ring.values(&[1, 0, 1], &[0, 1, 2], &Limits::none()), Ok(vec![1, 2, 5]));
    /// ```
    pub fn values(
        &self,
        f: &[R::Element],
        points: &[R::Element],
        limits: &Limits,
    ) -> Result<Poly<R>> {
        // Where the numbers of a ring get longer, those in the remainders would be longest of all.
        let base = self.base();
        if points.len() <= FEW || f.len() <= FEW || base.size().is_zero() {
            return base.values(f, points, limits);
        }
        let rests = Tree::new(self, points, limits)?.remainders(self, f, limits)?;
        let mut out = Vec::with_capacity(points.len());
        for (group, f) in points.chunks(FEW).zip(&rests) {
            out.append(&mut base.values(f, group, limits)?);
        }
        Ok(out)
    }
}

impl<F: Field> PolyRing<F> {
    /// The polynomial of lowest degree that has these values at these points, or an error if a point
    /// is there twice.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::PrimeField;
    /// let ring = PolyRing::new(PrimeField::new(7).unwrap(), "x");
    /// let f = ring.interpolate(&[0, 1, 2], &[1, 2, 5], &Limits::none());
    /// assert_eq!(f, Ok(vec![1, 0, 1]));
    /// ```
    pub fn interpolate(
        &self,
        points: &[F::Element],
        values: &[F::Element],
        limits: &Limits,
    ) -> Result<Poly<F>> {
        if points.len() != values.len() {
            return Err(Error::invalid("there have to be as many values as points"));
        }
        if points.is_empty() {
            return Ok(self.zero());
        }
        let tree = Tree::new(self, points, limits)?;
        let whole = &tree.levels[tree.levels.len() - 1][0];
        // Lagrange: the sum of value / slope(point) * whole / (x - point).
        let slopes = self.values(&self.derivative(whole), points, limits)?;
        let factor = |(value, slope)| {
            let twice = |_| Error::invalid("the same point is there twice");
            self.base().divide(value, slope).map_err(twice)
        };
        let factors: Vec<_> = values.iter().zip(&slopes).map(factor).collect::<Result<_>>()?;
        let groups = points.chunks(FEW).zip(factors.chunks(FEW)).zip(&tree.levels[0]);
        let mut sums: Vec<_> = groups
            .map(|((points, factors), product)| self.group_sum(points, factors, product))
            .collect();
        for level in &tree.levels[..tree.levels.len() - 1] {
            sums = self.join_sums(&sums, level, limits)?;
        }
        Ok(sums.swap_remove(0))
    }

    /// The sum of `factor * product / (x - point)` for a few points.
    fn group_sum(
        &self,
        points: &[F::Element],
        factors: &[F::Element],
        product: &[F::Element],
    ) -> Poly<F> {
        let base = self.base();
        let mut sum = vec![base.zero(); points.len()];
        for (point, factor) in points.iter().zip(factors) {
            // Horner's method gives the coefficients of the quotient, from the highest one on.
            let mut quotient = vec![base.zero(); points.len()];
            let mut last = base.zero();
            for (out, c) in quotient.iter_mut().zip(&product[1..]).rev() {
                let mut next = c.clone();
                base.add_product(&mut next, &last, point);
                *out = next.clone();
                last = next;
            }
            base.add_multiple(&mut sum, factor, &quotient);
        }
        self.trim(sum)
    }

    /// Joins the sums of two groups at a time: each times the product of the other group.
    fn join_sums(
        &self,
        sums: &[Poly<F>],
        products: &[Poly<F>],
        limits: &Limits,
    ) -> Result<Vec<Poly<F>>> {
        let join = |i: usize| match (sums.get(i..i + 2), products.get(i..i + 2)) {
            (Some([a, b]), Some([p, q])) => {
                Ok(self.add(&self.multiply(a, q, limits)?, &self.multiply(b, p, limits)?))
            }
            // The last one has no partner.
            _ => Ok(sums[i].clone()),
        };
        (0..sums.len()).step_by(2).map(join).collect()
    }
}
