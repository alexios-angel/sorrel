//! Hensel lifting: from the factors of a polynomial modulo a prime p to its factors modulo a power of p.
//!
//! The factors sit at the leaves of a tree, and each inner node holds the product of the two below
//! it, with s and t such that s g + t h = 1 for its two parts g and h. One step goes from modulo m to
//! modulo m q for some q that divides m, so the precision doubles at most (von zur Gathen and Gerhard,
//! "Modern Computer Algebra", third edition, 2013). As in FLINT, the step works with the error
//! (f - g h) / m modulo q, whose numbers are only as long as q, so they are words until q gets that
//! large. The last step leaves s and t behind, since they are only needed if the factors are lifted
//! further, and then they catch up first.

use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_poly::{Poly, PolyRing, field_extended_gcd};
use sorrel_ring::{LongResiduesModN, PrimeField, ResiduesModN, Ring, ZZ};

/// The numbers modulo some q, from 0 to q - 1, in words or as integers.
trait Remainders: Ring {
    /// The number as an integer.
    fn value(&self, x: &Self::Element) -> Integer;
}

impl Remainders for ResiduesModN {
    fn value(&self, x: &u64) -> Integer {
        Integer::from(*x)
    }
}

impl Remainders for LongResiduesModN {
    fn value(&self, x: &Integer) -> Integer {
        x.clone()
    }
}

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

/// The factors of a polynomial f modulo powers of p, which can be lifted further.
pub(crate) struct Lifting<'a> {
    f: &'a [Integer],
    p: Integer,
    tree: Node,
    /// The factors are known modulo p^exponent, and s and t modulo p^inverses.
    exponent: u64,
    inverses: u64,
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
    Lifting::new(f, field, factors, limits)?.factors(exponent, limits)
}

impl<'a> Lifting<'a> {
    /// The factors of f modulo p, which have no factor in common.
    pub(crate) fn new(
        f: &'a [Integer],
        field: &PrimeField,
        factors: Vec<Vec<u64>>,
        limits: &Limits,
    ) -> Result<Lifting<'a>> {
        let (tree, _) = build(&PolyRing::new(*field, "x"), factors, limits)?;
        let p = Integer::from(field.modulus().value());
        Ok(Lifting { f, p, tree, exponent: 1, inverses: 1 })
    }

    /// The factors modulo p^exponent, for an exponent at least as large as the last one. The last step
    /// leaves s and t behind, and they catch up at the start of the next lifting.
    pub(crate) fn factors(&mut self, exponent: u64, limits: &Limits) -> Result<Vec<Vec<Integer>>> {
        if self.inverses < self.exponent && exponent > self.exponent {
            let from = self.p.power(self.inverses);
            let gain = self.p.power(self.exponent - self.inverses);
            self.tree.lift_inverses(&from, &gain, limits)?;
            self.inverses = self.exponent;
        }
        // The precisions on the way, from the last one down: each is at most twice the one before.
        let mut steps = vec![exponent];
        while let Some(&last) = steps.last()
            && last > self.exponent
        {
            steps.push(last.div_ceil(2).max(self.exponent));
        }
        for pair in steps.windows(2).rev() {
            let (from, gain) = (self.p.power(pair[1]), self.p.power(pair[0] - pair[1]));
            let target = monic(self.f, &(&from * &gain))?;
            let again = pair[0] < exponent;
            self.tree.lift(target, &from, &gain, again, limits)?;
            (self.exponent, self.inverses) = (pair[0], if again { pair[0] } else { pair[1] });
        }
        let mut leaves = Vec::new();
        self.tree.leaves(&mut leaves);
        Ok(leaves)
    }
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
    /// modulo m q, and the same as the product modulo m. The s and t are lifted too if there is to be
    /// another step.
    fn lift(
        &mut self,
        target: Vec<Integer>,
        m: &Integer,
        q: &Integer,
        again: bool,
        limits: &Limits,
    ) -> Result<()> {
        if let Some(split) = &mut self.split {
            limits.check()?;
            let [g, h] = split.step(&target, m, q, again, limits)?;
            split.left.lift(g, m, q, again, limits)?;
            split.right.lift(h, m, q, again, limits)?;
        }
        self.poly = target;
        Ok(())
    }

    fn leaves(&self, list: &mut Vec<Vec<Integer>>) {
        match &self.split {
            Some(split) => {
                split.left.leaves(list);
                split.right.leaves(list);
            }
            None => list.push(self.poly.clone()),
        }
    }

    /// Lifts each s and t from modulo m to modulo m q, where the parts are known modulo m q already.
    fn lift_inverses(&mut self, m: &Integer, q: &Integer, limits: &Limits) -> Result<()> {
        if let Some(split) = &mut self.split {
            limits.check()?;
            split.catch_up(m, q, limits)?;
            split.left.lift_inverses(m, q, limits)?;
            split.right.lift_inverses(m, q, limits)?;
        }
        Ok(())
    }
}

impl Split {
    /// One step, in words modulo q if q fits in one.
    fn step(
        &mut self,
        target: &[Integer],
        m: &Integer,
        q: &Integer,
        again: bool,
        limits: &Limits,
    ) -> Result<[Vec<Integer>; 2]> {
        if let Some(word) = q.to_u64() {
            let ring = PolyRing::new(ResiduesModN::new(word)?, "x");
            return self.lift(&ring, target, m, again, limits);
        }
        let ring = PolyRing::new(LongResiduesModN::new(q.clone())?, "x");
        self.lift(&ring, target, m, again, limits)
    }

    /// Lifts s and t from modulo m to modulo m q, in words modulo q if q fits in one.
    fn catch_up(&mut self, m: &Integer, q: &Integer, limits: &Limits) -> Result<()> {
        let parts = [self.left.poly.clone(), self.right.poly.clone()];
        let parts = [parts[0].as_slice(), parts[1].as_slice()];
        if let Some(word) = q.to_u64() {
            let ring = PolyRing::new(ResiduesModN::new(word)?, "x");
            return self.lift_inverses(&ring, parts, m, limits);
        }
        let ring = PolyRing::new(LongResiduesModN::new(q.clone())?, "x");
        self.lift_inverses(&ring, parts, m, limits)
    }

    /// The two parts modulo m q whose product is the target, and s and t to match them if needed
    /// again. With c = (target - g h) / m, the parts are g + m (c t mod g) and h + m (c s mod h).
    fn lift<R: Remainders>(
        &mut self,
        ring: &PolyRing<R>,
        target: &[Integer],
        m: &Integer,
        again: bool,
        limits: &Limits,
    ) -> Result<[Vec<Integer>; 2]> {
        let (g, h) = (&self.left.poly, &self.right.poly);
        let product = ZZ.mul_polys(g, h, limits)?;
        let error = excess(ring, target, &product, m);
        let g = add_times(ring, g, &correction(ring, &error, &self.t, g, limits)?, m);
        let h = add_times(ring, h, &correction(ring, &error, &self.s, h, limits)?, m);
        if again {
            self.lift_inverses(ring, [&g, &h], m, limits)?;
        }
        Ok([g, h])
    }

    /// With d = (1 - s g - t h) / m for the new parts g and h, s gets m (d s mod h) and t gets
    /// m (d t mod g).
    fn lift_inverses<R: Remainders>(
        &mut self,
        ring: &PolyRing<R>,
        [g, h]: [&[Integer]; 2],
        m: &Integer,
        limits: &Limits,
    ) -> Result<()> {
        let mut sum = ZZ.mul_polys(&self.s, g, limits)?;
        ZZ.add_poly_product(&mut sum, &self.t, h, limits)?;
        let error = excess(ring, &[Integer::ONE], &sum, m);
        let s = correction(ring, &error, &self.s, h, limits)?;
        let t = correction(ring, &error, &self.t, g, limits)?;
        self.s = add_times(ring, &self.s, &s, m);
        self.t = add_times(ring, &self.t, &t, m);
        Ok(())
    }
}

/// (a - b) / m modulo q, where m divides a - b.
fn excess<R: Remainders>(ring: &PolyRing<R>, a: &[Integer], b: &[Integer], m: &Integer) -> Poly<R> {
    let zero = Integer::ZERO;
    let at = |list: &[Integer], i: usize| list.get(i).unwrap_or(&zero).clone();
    let length = a.len().max(b.len());
    let each = (0..length).map(|i| ring.base().integer(&(at(a, i) - at(b, i)).exact_quotient(m)));
    ring.trim(each.collect())
}

/// (e c) modulo g, modulo q, for g with 1 as its highest coefficient.
fn correction<R: Remainders>(
    ring: &PolyRing<R>,
    e: &[R::Element],
    c: &[Integer],
    g: &[Integer],
    limits: &Limits,
) -> Result<Poly<R>> {
    let reduce = |list: &[Integer]| -> Poly<R> {
        ring.trim(list.iter().map(|x| ring.base().integer(x)).collect())
    };
    let (g, c) = (reduce(g), reduce(c));
    let (_, low) = ring.div_rem_by_unit(e, &g, limits)?;
    let (_, rest) = ring.div_rem_by_unit(&ring.multiply(&low, &c, limits)?, &g, limits)?;
    Ok(rest)
}

/// a + m b, where b is shorter than a or as long.
fn add_times<R: Remainders>(
    ring: &PolyRing<R>,
    a: &[Integer],
    b: &[R::Element],
    m: &Integer,
) -> Vec<Integer> {
    let mut sum = a.to_vec();
    sum.resize(a.len().max(b.len()), Integer::ZERO);
    sum.iter_mut().zip(b).for_each(|(x, y)| *x = &*x + &(m * &ring.base().value(y)));
    sum
}
