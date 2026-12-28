//! Distinct-degree factorisation over a finite field with q elements: the product of all factors of each
//! degree.
//!
//! An irreducible polynomial of degree d divides x^(q^k) - x^(q^i) exactly when d divides k - i. With
//! l baby steps x^(q^i) for i below l, and giant steps x^(q^(lj)), the product of the differences of
//! x^(q^(lj)) and all baby steps holds every factor whose degree is between l(j - 1) + 1 and lj. A gcd
//! takes these out, and a few more split them by degree (Kaltofen and Shoup, "Subquadratic-time
//! factoring of polynomials over finite fields", 1998; von zur Gathen and Shoup, "Computing Frobenius
//! maps and factoring polynomials", 1992). The steps come from compositions, which cost far less than
//! powers when q is large.

use crate::compose::{Powers, mul_mod};
use crate::finite::FiniteField;
use sorrel_base::{Limits, Result};
use sorrel_poly::{Poly, PolyDivisor, PolyRing};
use sorrel_ring::Ring;

/// The integer square root, rounded up.
pub(crate) fn sqrt_up(n: usize) -> usize {
    let mut root = (n as f64).sqrt() as usize;
    while root * root < n {
        root += 1;
    }
    while root > 0 && (root - 1) * (root - 1) >= n {
        root -= 1;
    }
    root
}

/// What the search keeps from one interval of degrees to the next.
struct Search<'a, F: FiniteField> {
    ring: &'a PolyRing<F>,
    /// The baby steps x^(q^i) modulo f, for i from 0 to l.
    baby: Vec<Poly<F>>,
    /// The giant step x^(q^(lj)) modulo f.
    step: Poly<F>,
    /// The part of f whose factors are not known yet, with its divisor.
    rest: PolyDivisor<F>,
    found: Vec<(usize, Poly<F>)>,
}

/// The products of the factors of each degree of a monic polynomial without square factors: a list
/// of (degree, product) by degree. With `is_test`, it stops at the first factor found.
pub(crate) fn distinct_degrees<F: FiniteField>(
    ring: &PolyRing<F>,
    f: &[F::Element],
    is_test: bool,
    limits: &Limits,
) -> Result<Vec<(usize, Poly<F>)>> {
    let degree = f.len().saturating_sub(1);
    if degree <= 1 {
        return Ok(if degree == 1 { vec![(1, f.to_vec())] } else { Vec::new() });
    }
    // Each interval costs l products, and each step a composition: about as many baby steps as giant
    // steps are best.
    let l = sqrt_up(degree.div_ceil(2));
    let divisor = PolyDivisor::new(ring, f, 2 * f.len(), limits)?;
    let baby = baby_steps(ring, &divisor, l, limits)?;
    let giant = Powers::new(ring, &divisor, &baby[l], sqrt_up(degree * degree / (2 * l)), limits)?;
    let (step, rest) = (baby[l].clone(), divisor.clone());
    let mut search = Search { ring, baby, step, rest, found: Vec::new() };
    for j in 1.. {
        limits.check()?;
        // Below twice the lowest degree of the interval, the rest is one factor or nothing.
        let is_done = search.rest.divisor().len() <= 2 * (l * (j - 1) + 1);
        if is_done || (is_test && !search.found.is_empty()) {
            break;
        }
        search.interval(j, limits)?;
        let step = std::mem::take(&mut search.step);
        search.step = giant.compose(ring, &divisor, &[step], limits)?.pop().unwrap_or_default();
    }
    Ok(search.finish())
}

/// x^(q^i) modulo the divisor for i from 0 to l: by powers when q is small, else by compositions.
fn baby_steps<F: FiniteField>(
    ring: &PolyRing<F>,
    divisor: &PolyDivisor<F>,
    l: usize,
    limits: &Limits,
) -> Result<Vec<Poly<F>>> {
    let size = ring.base().size();
    let x = divisor.remainder(ring, &ring.generator(), limits)?;
    let frobenius = divisor.power(ring, &x, &size, limits)?;
    let mut steps = vec![x, frobenius];
    let degree = divisor.divisor().len() - 1;
    // A power costs about 1.5 log2(q) products modulo f, and a composition about 2 (2 deg f)^(1/4)
    // and a product of matrices.
    if 3 * size.bits() < 4 * sqrt_up(sqrt_up(2 * degree)) + 6 {
        while steps.len() <= l {
            let last = steps[steps.len() - 1].clone();
            steps.push(divisor.power(ring, &last, &size, limits)?);
        }
        return Ok(steps);
    }
    let powers = Powers::new(ring, divisor, &steps[1], sqrt_up(l * degree), limits)?;
    while steps.len() <= l {
        let last = steps[steps.len() - 1].clone();
        steps.extend(powers.compose(ring, divisor, &[last], limits)?);
    }
    Ok(steps)
}

impl<F: FiniteField> Search<'_, F> {
    /// Takes the factors with degrees from l(j - 1) + 1 to lj out of the rest.
    fn interval(&mut self, j: usize, limits: &Limits) -> Result<()> {
        let ring = self.ring;
        let l = self.baby.len() - 1;
        let rest = self.rest.divisor().to_vec();
        let step = self.rest.remainder(ring, &self.step, limits)?;
        let mut product = ring.one();
        // A factor of degree d above half the degree of the rest is all of it, and comes out at the end.
        for degree in (l * (j - 1) + 1..=l * j).take_while(|d| 2 * d < rest.len()) {
            limits.check()?;
            let baby = self.rest.remainder(ring, &self.baby[l * j - degree], limits)?;
            product = mul_mod(ring, &self.rest, &product, &ring.sub(&step, &baby), limits)?;
        }
        let found = ring.gcd(&product, &rest, limits)?;
        if found.len() <= 1 {
            return Ok(());
        }
        let left = ring.divide_exactly(&rest, &found, limits)?;
        self.rest = PolyDivisor::new(ring, &left, 2 * left.len(), limits)?;
        self.split(found, &step, j, limits)
    }

    /// Splits the factors of one interval by their degree.
    fn split(
        &mut self,
        mut part: Poly<F>,
        step: &Poly<F>,
        j: usize,
        limits: &Limits,
    ) -> Result<()> {
        let ring = self.ring;
        let l = self.baby.len() - 1;
        for degree in l * (j - 1) + 1..=l * j {
            limits.check()?;
            if part.len() <= 2 * degree {
                break;
            }
            let difference = ring.sub(step, &self.baby[l * j - degree]);
            let common = ring.gcd(&difference, &part, limits)?;
            if common.len() > 1 {
                part = ring.divide_exactly(&part, &common, limits)?;
                self.found.push((degree, common));
            }
        }
        // Nothing of a smaller degree is left, so this is one factor, or nothing.
        if part.len() > 1 {
            self.found.push((part.len() - 1, part));
        }
        Ok(())
    }

    /// The factors by degree, with the rest as the last one.
    fn finish(mut self) -> Vec<(usize, Poly<F>)> {
        let rest = self.rest.divisor();
        if rest.len() > 1 {
            self.found.push((rest.len() - 1, rest.to_vec()));
        }
        self.found.sort_by_key(|(degree, _)| *degree);
        self.found
    }
}
