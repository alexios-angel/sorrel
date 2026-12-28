//! Hensel lifting: from the factors of a polynomial modulo a prime p to its factors modulo a power of p.
//!
//! The factors sit at the leaves of a tree, and each inner node holds the product of the two below
//! it, with s and t such that s g + t h = 1 for its two parts g and h. One step goes from modulo m to
//! modulo m q for some q that divides m, so the precision doubles at most (von zur Gathen and Gerhard,
//! "Modern Computer Algebra", third edition, 2013). As in FLINT, the step works with the error
//! (f - g h) / m modulo q, whose numbers are only as long as q.

use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_poly::{Poly, PolyRing, field_extended_gcd};
use sorrel_ring::{LongResiduesModN, PrimeField, Ring, ZZ};

/// The polynomials modulo some number, with coefficients from 0 on below it.
type Residues = PolyRing<LongResiduesModN>;

/// A product of some of the factors, with 1 as its highest coefficient, modulo the current precision.
struct Node {
    poly: Vec<Integer>,
    split: Option<Box<Split>>,
}

/// The two parts of a product, and s and t with s * left + t * right = 1.
struct Split {
    left: Node,
    right: Node,
    s: Vec<Integer>,
    t: Vec<Integer>,
}

/// The factors of f modulo p^exponent with 1 as their highest coefficients, from those modulo p, which
/// have no factor in common. The product of the factors is f divided by its highest coefficient.
pub(crate) fn lift(
    f: &[Integer],
    field: &PrimeField,
    factors: Vec<Vec<u64>>,
    exponent: u64,
    limits: &Limits,
) -> Result<Vec<Vec<Integer>>> {
    let ring = PolyRing::new(*field, "x");
    let (mut tree, _) = build(&ring, factors, limits)?;
    let p = Integer::from(field.modulus().value());
    // The precisions on the way, from the last one down: each is at most twice the one before.
    let mut steps = vec![exponent];
    while let Some(&last) = steps.last()
        && last > 1
    {
        steps.push(last.div_ceil(2));
    }
    for pair in steps.windows(2).rev() {
        let (from, gain) = (p.power(pair[1]), p.power(pair[0] - pair[1]));
        let target = monic(f, &(&from * &gain))?;
        tree.lift(target, &from, &gain, limits)?;
    }
    let mut leaves = Vec::new();
    tree.leaves(&mut leaves);
    Ok(leaves)
}

/// f divided by its highest coefficient, modulo m.
fn monic(f: &[Integer], m: &Integer) -> Result<Vec<Integer>> {
    let ring = LongResiduesModN::new(m.clone())?;
    let unit = ring.inverse(&ring.integer(&f[f.len() - 1]))?;
    Ok(f.iter().map(|c| ring.mul(&ring.integer(c), &unit)).collect())
}

/// The tree for the factors modulo p, and their product.
fn build(
    ring: &PolyRing<PrimeField>,
    mut factors: Vec<Vec<u64>>,
    limits: &Limits,
) -> Result<(Node, Vec<u64>)> {
    if factors.len() <= 1 {
        let factor = factors.pop().unwrap_or_default();
        return Ok((Node { poly: integers(&factor), split: None }, factor));
    }
    let right = factors.split_off(middle(&factors));
    join(ring, build(ring, factors, limits)?, build(ring, right, limits)?, limits)
}

/// Where to cut the list so that both halves have about the same degree, which keeps the products in
/// the tree balanced.
fn middle(factors: &[Vec<u64>]) -> usize {
    let total: usize = factors.iter().map(Vec::len).sum();
    let mut sum = 0;
    let before = factors.iter().take_while(|g| {
        sum += g.len();
        2 * sum < total
    });
    before.count().clamp(1, factors.len() - 1)
}

/// The node above two others, with its product modulo p.
fn join(
    ring: &PolyRing<PrimeField>,
    (left, a): (Node, Vec<u64>),
    (right, b): (Node, Vec<u64>),
    limits: &Limits,
) -> Result<(Node, Vec<u64>)> {
    let [_, s, t] = field_extended_gcd(ring.base(), &a, &b, limits)?;
    let product = ring.multiply(&a, &b, limits)?;
    let split = Split { left, right, s: integers(&s), t: integers(&t) };
    Ok((Node { poly: integers(&product), split: Some(Box::new(split)) }, product))
}

fn integers(list: &[u64]) -> Vec<Integer> {
    list.iter().map(|&c| Integer::from(c)).collect()
}

impl Node {
    /// Lifts the factors below from modulo m to modulo m q, where `target` is the product of them all
    /// modulo m q, and the same as the product modulo m.
    fn lift(
        &mut self,
        target: Vec<Integer>,
        m: &Integer,
        q: &Integer,
        limits: &Limits,
    ) -> Result<()> {
        if let Some(split) = &mut self.split {
            limits.check()?;
            let [g, h] = split.lift(&target, m, q, limits)?;
            split.left.lift(g, m, q, limits)?;
            split.right.lift(h, m, q, limits)?;
        }
        self.poly = target;
        Ok(())
    }

    fn leaves(self, list: &mut Vec<Vec<Integer>>) {
        match self.split {
            Some(split) => {
                split.left.leaves(list);
                split.right.leaves(list);
            }
            None => list.push(self.poly),
        }
    }
}

impl Split {
    /// The two parts modulo m q whose product is the target. Then s and t are lifted to match them.
    ///
    /// With c = (target - g h) / m, the parts are g + m (c t mod g) and h + m (c s mod h). With
    /// d = (1 - s G - t H) / m for the new parts G and H, s gets m (d s mod H) and t gets m (d t mod G).
    fn lift(
        &mut self,
        target: &[Integer],
        m: &Integer,
        q: &Integer,
        limits: &Limits,
    ) -> Result<[Vec<Integer>; 2]> {
        let ring = PolyRing::new(LongResiduesModN::new(q.clone())?, "x");
        let (g, h) = (&self.left.poly, &self.right.poly);
        let product = ZZ.mul_polys(g, h, limits)?;
        let error = excess(&ring, target, &product, m);
        let g = add_times(g, &correction(&ring, &error, &self.t, g, limits)?, m);
        let h = add_times(h, &correction(&ring, &error, &self.s, h, limits)?, m);
        let mut sum = ZZ.mul_polys(&self.s, &g, limits)?;
        ZZ.add_poly_product(&mut sum, &self.t, &h, limits)?;
        let error = excess(&ring, &[Integer::ONE], &sum, m);
        let s = correction(&ring, &error, &self.s, &h, limits)?;
        let t = correction(&ring, &error, &self.t, &g, limits)?;
        self.s = add_times(&self.s, &s, m);
        self.t = add_times(&self.t, &t, m);
        Ok([g, h])
    }
}

/// (a - b) / m modulo q, where m divides a - b.
fn excess(ring: &Residues, a: &[Integer], b: &[Integer], m: &Integer) -> Poly<LongResiduesModN> {
    let zero = Integer::ZERO;
    let at = |list: &[Integer], i: usize| list.get(i).unwrap_or(&zero).clone();
    let length = a.len().max(b.len());
    let each = (0..length).map(|i| ring.base().integer(&(at(a, i) - at(b, i)).exact_quotient(m)));
    ring.trim(each.collect())
}

/// (e c) modulo g, modulo q, for g with 1 as its highest coefficient.
fn correction(
    ring: &Residues,
    e: &[Integer],
    c: &[Integer],
    g: &[Integer],
    limits: &Limits,
) -> Result<Poly<LongResiduesModN>> {
    let reduce = |list: &[Integer]| -> Vec<Integer> {
        ring.trim(list.iter().map(|x| ring.base().integer(x)).collect())
    };
    let (g, c) = (reduce(g), reduce(c));
    let (_, low) = ring.div_rem_by_unit(e, &g, limits)?;
    let (_, rest) = ring.div_rem_by_unit(&ring.multiply(&low, &c, limits)?, &g, limits)?;
    Ok(rest)
}

/// a + m b, where b is shorter than a or as long.
fn add_times(a: &[Integer], b: &[Integer], m: &Integer) -> Vec<Integer> {
    let mut sum = a.to_vec();
    sum.resize(a.len().max(b.len()), Integer::ZERO);
    sum.iter_mut().zip(b).for_each(|(x, y)| *x = &*x + &(m * y));
    sum
}
