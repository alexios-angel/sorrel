//! Products: how the monomials become keys, and which method is the best one.

use crate::Multivariate;
use crate::packing::Packing;
use crate::ranges::{Key, Terms};
use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Limits, Result};
use sorrel_ring::Ring;
use std::collections::BTreeMap;

/// An array for all monomials up to the largest exponents pays when there are at most so many of them for
/// each product of two terms.
const CELLS_PER_PRODUCT: u64 = 4;

/// How the fields of a monomial become one number.
pub(crate) enum Shape {
    /// The place in an array with so many entries in each direction.
    Places(Vec<u64>),
    /// The fields next to each other, with so many bits for each.
    Bits(Vec<u32>),
}

impl Shape {
    /// The keys of these monomials.
    pub fn keys<K: Key>(&self, packing: &Packing, monomials: &[u64]) -> Vec<K> {
        let mut fields = vec![0; self.fields()];
        let mut key = |monomial| {
            packing.unpack(monomial, &mut fields);
            let fields = fields.iter().map(|&field| u128::from(field));
            K::from_wide(match self {
                Shape::Places(sizes) => {
                    fields.zip(sizes).fold(0, |key, (field, &size)| key * u128::from(size) + field)
                }
                Shape::Bits(bits) => {
                    fields.zip(bits).fold(0, |key, (field, bits)| key << bits | field)
                }
            })
        };
        monomials.chunks_exact(packing.words()).map(&mut key).collect()
    }

    fn fields(&self) -> usize {
        match self {
            Shape::Places(sizes) => sizes.len(),
            Shape::Bits(bits) => bits.len(),
        }
    }

    /// How many bits a key has.
    fn bits(&self) -> u32 {
        match self {
            Shape::Places(_) => 64,
            Shape::Bits(bits) => bits.iter().sum(),
        }
    }

    /// The monomials with these keys.
    pub fn monomials<K: Key>(&self, packing: &Packing, keys: &[K]) -> Vec<u64> {
        let mut fields = vec![0; self.fields()];
        let mut out = Vec::with_capacity(keys.len() * packing.words());
        for key in keys {
            self.split(key.to_wide(), &mut fields);
            packing.pack(&fields, &mut out);
        }
        out
    }

    pub fn split(&self, mut key: u128, fields: &mut [u64]) {
        match self {
            Shape::Places(sizes) => {
                // All places fit into a word, and a word is divided much faster.
                let mut place = key as u64;
                for (field, &size) in fields.iter_mut().zip(sizes).rev() {
                    (place, *field) = (place / size, place % size);
                }
            }
            Shape::Bits(bits) => {
                for (field, &bits) in fields.iter_mut().zip(bits).rev() {
                    *field = (key & ((1 << bits) - 1)) as u64;
                    key >>= bits;
                }
            }
        }
    }
}

impl<R: Multivariate> MPolyRing<R> {
    /// The product, or an error if a limit was reached or a degree is 2^63 or more.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let f = ring.from_terms([([1, 0], 1.into()), ([0, 1], 1.into())]).unwrap();
    /// let square = ring.multiply(&f, &f, &Limits::none()).unwrap();
    /// assert_eq!(ring.text(&square), "x**2 + 2*x*y + y**2");
    /// ```
    pub fn multiply(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        limits.check()?;
        let (a, b) = if a.len() <= b.len() { (a, b) } else { (b, a) };
        if a.is_empty() {
            return Ok(self.zero());
        }
        let [of_a, of_b] = [a, b].map(|f| self.packing_of(f).largest(&f.monomials));
        // No field of the product is larger than this. Both numbers are below 2^63.
        let largest: Vec<u64> = of_a.iter().zip(&of_b).map(|(a, b)| a + b).collect();
        let top = largest.iter().copied().max().unwrap_or(0);
        let packing = Packing::for_number(self.fields(), top)?;
        if a.len() == 1 {
            return self.multiply_by_term(a, b, &packing, limits);
        }
        let products = (a.len() as u64).saturating_mul(b.len() as u64);
        let cells = largest.iter().try_fold(1u64, |cells, n| cells.checked_mul(n + 1));
        if let Some(cells) = cells.filter(|&n| n / CELLS_PER_PRODUCT <= products) {
            let shape = Shape::Places(largest.iter().map(|n| n + 1).collect());
            return self.multiply_by_keys::<u64>([a, b], &packing, &shape, Some(cells), limits);
        }
        if packing.words() == 1 {
            let [a, b] = [a, b].map(|f| Terms { keys: &f.monomials[..], numbers: &f.coefficients });
            let (keys, coefficients) = self.base().mul_terms(a, b, None, limits)?;
            return self.assemble(packing, keys, coefficients);
        }
        let shape = Shape::Bits(largest.iter().map(|n| 64 - n.leading_zeros()).collect());
        match shape.bits() {
            0..=63 => self.multiply_by_keys::<u64>([a, b], &packing, &shape, None, limits),
            64..=127 => self.multiply_by_keys::<u128>([a, b], &packing, &shape, None, limits),
            _ => self.multiply_long([a, b], &packing, limits),
        }
    }

    /// The product of a single term and a polynomial. The packing has room for it.
    pub(crate) fn multiply_by_term(
        &self,
        term: &MPoly<R::Element>,
        f: &MPoly<R::Element>,
        packing: &Packing,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let factor = self.repacked(term, packing);
        let mut monomials = self.repacked(f, packing).into_owned();
        for monomial in monomials.chunks_exact_mut(packing.words()) {
            monomial.iter_mut().zip(factor.iter()).for_each(|(word, more)| *word += more);
        }
        let number = &term.coefficients[0];
        let product = |c| self.base().mul_within(c, number, limits);
        let coefficients = f.coefficients.iter().map(product).collect::<Result<Vec<_>>>()?;
        let product = self.without_zeros(MPoly { words: packing.words(), monomials, coefficients });
        self.assemble(*packing, product.monomials, product.coefficients)
    }

    /// The product by way of keys of this shape. When there is a number of cells, all keys are below it.
    fn multiply_by_keys<K: Key>(
        &self,
        factors: [&MPoly<R::Element>; 2],
        packing: &Packing,
        shape: &Shape,
        cells: Option<u64>,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let keys = factors.map(|f| shape.keys::<K>(&self.packing_of(f), &f.monomials));
        let [a, b] = [0, 1].map(|i| Terms { keys: &keys[i], numbers: &factors[i].coefficients });
        let cells = cells.and_then(|cells| usize::try_from(cells).ok());
        let (keys, coefficients) = self.base().mul_terms(a, b, cells, limits)?;
        self.assemble(*packing, shape.monomials(packing, &keys), coefficients)
    }

    /// The product when the exponents need so many bits that the keys are lists of words. That takes much
    /// longer, but it needs some forty variables.
    fn multiply_long(
        &self,
        factors: [&MPoly<R::Element>; 2],
        packing: &Packing,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let words = packing.words();
        let keys = factors.map(|f| self.repacked(f, packing));
        let [a, b] = [0, 1].map(|i| keys[i].chunks_exact(words).zip(&factors[i].coefficients));
        let mut sums = BTreeMap::new();
        for x in a {
            let _room = limits.room(sums.len() * (8 * words + size_of::<R::Element>()))?;
            b.clone().try_for_each(|y| self.add_long(&mut sums, x, y, limits))?;
        }
        let (keys, coefficients): (Vec<_>, _) = sums.into_iter().rev().unzip();
        let product = MPoly { words, monomials: keys.concat(), coefficients };
        let product = self.without_zeros(product);
        self.assemble(*packing, product.monomials, product.coefficients)
    }

    /// Adds the product of two terms to sums whose keys are lists of words.
    fn add_long(
        &self,
        sums: &mut BTreeMap<Vec<u64>, R::Element>,
        a: (&[u64], &R::Element),
        b: (&[u64], &R::Element),
        limits: &Limits,
    ) -> Result<()> {
        let key = a.0.iter().zip(b.0).map(|(a, b)| a + b).collect();
        let sum = sums.entry(key).or_insert_with(|| self.base().zero());
        self.base().add_to(sum, &self.base().mul_within(a.1, b.1, limits)?);
        Ok(())
    }
}
