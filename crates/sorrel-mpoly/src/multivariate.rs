//! What each ring of coefficients does in its own way.

use crate::ranges::{self, Key, Product, Terms};
use crate::ring::MPolyRing;
use crate::sums::{LongSums, ResidueSums, RingSums, WordSums};
use sorrel_base::{Limits, Result};
use sorrel_finite::{PolyResidues, SmallField};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::{Coefficients, PolyRing};
use sorrel_ring::{
    Field, Integers, Kind, LongResidues, Rationals, Residues, Ring, ZZ, common_denominator,
};

/// An integer with more bits than this takes so long to multiply that the limits have to be asked then.
const LONG: usize = 1 << 12;

/// A ring that can have polynomials in several variables over it.
///
/// Everything here has a version that is right for every ring, so a new ring only needs the line
/// `impl Multivariate for NewRing {}`. A ring replaces a function where a benchmark shows that this pays.
pub trait Multivariate: Ring {
    /// The product of two polynomials, of which the first one has no more terms than the second one. When
    /// there is a number of cells, all keys of the product are below it.
    fn mul_terms<K: Key>(
        &self,
        a: Terms<'_, K, Self::Element>,
        b: Terms<'_, K, Self::Element>,
        cells: Option<usize>,
        limits: &Limits,
    ) -> Result<Product<K, Self::Element>> {
        // Lists are multiplied with Karatsuba's method at worst, and that saves about this much.
        if a.is_dense(&b, cells, |cells| 4 * cells.isqrt()) {
            return by_lists(self, a, b, limits);
        }
        let sums = RingSums { ring: self, limits: Some(limits) };
        multiply_with(&sums, a, b, cells, limits)
    }
}

/// The product of two polynomials whose coefficients are references.
fn multiply_with<'a, R: Ring, K: Key>(
    sums: &RingSums<'a, R>,
    a: Terms<'a, K, R::Element>,
    b: Terms<'a, K, R::Element>,
    cells: Option<usize>,
    limits: &Limits,
) -> Result<Product<K, R::Element>> {
    let (of_a, of_b): (Vec<_>, Vec<_>) = (a.numbers.iter().collect(), b.numbers.iter().collect());
    ranges::multiply(sums, a.with(&of_a), b.with(&of_b), cells, limits)
}

/// The product by way of polynomials in one variable, whose coefficients are all cells (Kronecker, 1882).
fn by_lists<R: Ring, K: Key>(
    ring: &R,
    a: Terms<K, R::Element>,
    b: Terms<K, R::Element>,
    limits: &Limits,
) -> Result<Product<K, R::Element>> {
    let size = |terms: &Terms<K, R::Element>| terms.keys[0].to_wide() as usize + 1;
    let bytes = (size(&a) + size(&b)).saturating_mul(2 * size_of::<R::Element>());
    let _room = limits.room(bytes)?;
    let list = |terms: &Terms<K, R::Element>| {
        let mut list = vec![ring.zero(); size(terms)];
        for (key, number) in terms.keys.iter().zip(terms.numbers) {
            list[key.to_wide() as usize] = number.clone();
        }
        list
    };
    let product = ring.mul_polys(&list(&a), &list(&b), limits)?;
    let cells = product.into_iter().enumerate().rev().filter(|(_, number)| !ring.is_zero(number));
    Ok(cells.map(|(place, number)| (K::from_wide(place as u128), number)).unzip())
}

impl Multivariate for Integers {
    fn mul_terms<K: Key>(
        &self,
        a: Terms<'_, K, Integer>,
        b: Terms<'_, K, Integer>,
        cells: Option<usize>,
        limits: &Limits,
    ) -> Result<Product<K, Integer>> {
        let bits = [a, b].map(|f| f.numbers.iter().map(Integer::bits).max().unwrap_or(0));
        if a.is_dense(&b, cells, |_| 200) {
            return by_lists(self, a, b, limits);
        }
        let words = |f: Terms<K, Integer>| f.numbers.iter().map(Integer::to_i64).collect();
        let (of_a, of_b): (Option<Vec<i64>>, Option<Vec<i64>>) = (words(a), words(b));
        if let (Some(of_a), Some(of_b)) = (of_a, of_b) {
            let (a, b) = (a.with(&of_a), b.with(&of_b));
            // Each row has at most one product for a sum.
            let bits = bits[0] + bits[1] + (usize::BITS - a.keys.len().leading_zeros()) as usize;
            return match bits {
                0..=127 => ranges::multiply(&WordSums, a, b, cells, limits),
                _ => ranges::multiply(&LongSums, a, b, cells, limits),
            };
        }
        let is_long = bits[0].max(bits[1]) > LONG;
        let sums = RingSums { ring: self, limits: is_long.then_some(limits) };
        multiply_with(&sums, a, b, cells, limits)
    }
}

impl Multivariate for Rationals {
    /// A product of integers after the denominators have been taken out.
    fn mul_terms<K: Key>(
        &self,
        a: Terms<'_, K, Fraction>,
        b: Terms<'_, K, Fraction>,
        cells: Option<usize>,
        limits: &Limits,
    ) -> Result<Product<K, Fraction>> {
        let [(of_a, below_a), (of_b, below_b)] = [a, b].map(|f| common_denominator(f.numbers));
        let (keys, product) = ZZ.mul_terms(a.with(&of_a), b.with(&of_b), cells, limits)?;
        let below = below_a * below_b;
        let over = |x| Fraction::new(x, below.clone());
        Ok((keys, product.into_iter().map(over).collect::<Result<_>>()?))
    }
}

impl<T: Kind> Multivariate for Residues<T> {
    fn mul_terms<K: Key>(
        &self,
        a: Terms<'_, K, u64>,
        b: Terms<'_, K, u64>,
        cells: Option<usize>,
        limits: &Limits,
    ) -> Result<Product<K, u64>> {
        if a.is_dense(&b, cells, |_| 100) {
            return by_lists(self, a, b, limits);
        }
        ranges::multiply(&ResidueSums::new(self.modulus()), a, b, cells, limits)
    }
}

impl<T: Kind> Multivariate for LongResidues<T> {}
impl Multivariate for SmallField {}
impl<F: Field + Coefficients, T: Kind> Multivariate for PolyResidues<F, T> {}
impl<R: Ring> Multivariate for PolyRing<R> {}
impl<R: Multivariate> Multivariate for MPolyRing<R> {}
