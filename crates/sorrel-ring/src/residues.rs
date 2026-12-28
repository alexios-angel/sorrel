//! Integers modulo a number of one word.

use crate::lists;
use crate::ring::{Domain, Field, Ring};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;
use sorrel_word::{Modulus, is_prime, multiply_matrices, multiply_mod};
use std::fmt::Debug;
use std::marker::PhantomData;

/// What is known about a modulus. An algorithm for fields only accepts one that is known to be prime.
pub trait Kind: Copy + PartialEq + Debug + Send + Sync + 'static {}

/// A modulus that may be any number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Any;

/// A modulus that is a prime number or, among polynomials, one without factors.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Prime;

impl Kind for Any {}
impl Kind for Prime {}

/// The integers modulo a number below 2^64. An element is a word below the modulus.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Residues<K> {
    modulus: Modulus,
    kind: PhantomData<K>,
}

/// The integers modulo any number.
pub type ResiduesModN = Residues<Any>;
/// The field with a prime number of elements.
pub type PrimeField = Residues<Prime>;

impl Residues<Any> {
    /// The integers modulo `n`, which may be any number except 0.
    ///
    /// ```
    /// use sorrel_ring::{ResiduesModN, Ring};
    /// let ring = ResiduesModN::new(6).unwrap();
    /// assert_eq!(ring.mul(&4, &5), 2);
    /// assert!(ring.inverse(&3).is_err());
    /// ```
    pub fn new(n: u64) -> Result<Residues<Any>> {
        Ok(Residues { modulus: Modulus::new(n)?, kind: PhantomData })
    }
}

impl Residues<Prime> {
    /// The field with `p` elements, or an error if `p` is no prime number.
    ///
    /// ```
    /// use sorrel_ring::{PrimeField, Ring};
    /// assert_eq!(PrimeField::new(7).unwrap().inverse(&3), Ok(5));
    /// assert!(PrimeField::new(9).is_err());
    /// ```
    pub fn new(p: u64) -> Result<Residues<Prime>> {
        if !is_prime(p) {
            return Err(Error::invalid(format!("{p} is not a prime number")));
        }
        Residues::proven(p)
    }

    /// The field with `p` elements, when a test has shown already that `p` is a prime number.
    pub(crate) fn proven(p: u64) -> Result<Residues<Prime>> {
        Ok(Residues { modulus: Modulus::new(p)?, kind: PhantomData })
    }

    /// The same numbers, without the knowledge that they are a field.
    #[must_use]
    pub fn forget_prime(&self) -> Residues<Any> {
        Residues { modulus: self.modulus, kind: PhantomData }
    }
}

impl<K: Kind> Residues<K> {
    /// The modulus and its arithmetic.
    #[must_use]
    #[inline]
    pub fn modulus(&self) -> &Modulus {
        &self.modulus
    }
}

impl<K: Kind> Ring for Residues<K> {
    type Element = u64;

    #[inline]
    fn zero(&self) -> u64 {
        0
    }
    fn one(&self) -> u64 {
        self.modulus.reduce(1)
    }
    fn integer(&self, n: &Integer) -> u64 {
        n.modulo_word(&self.modulus)
    }
    #[inline]
    fn is_zero(&self, a: &u64) -> bool {
        *a == 0
    }
    #[inline]
    fn add(&self, a: &u64, b: &u64) -> u64 {
        self.modulus.add(*a, *b)
    }
    #[inline]
    fn sub(&self, a: &u64, b: &u64) -> u64 {
        self.modulus.sub(*a, *b)
    }
    #[inline]
    fn negate(&self, a: &u64) -> u64 {
        self.modulus.negate(*a)
    }
    #[inline]
    fn mul(&self, a: &u64, b: &u64) -> u64 {
        self.modulus.mul(*a, *b)
    }
    fn divide(&self, a: &u64, b: &u64) -> Result<u64> {
        Ok(self.modulus.mul(*a, self.modulus.inverse(*b)?))
    }
    fn inverse(&self, a: &u64) -> Result<u64> {
        self.modulus.inverse(*a)
    }
    fn characteristic(&self) -> Integer {
        Integer::from(self.modulus.value())
    }
    fn size(&self) -> Integer {
        self.characteristic()
    }
    fn text(&self, a: &u64) -> String {
        a.to_string()
    }
    #[inline]
    fn add_product(&self, sum: &mut u64, a: &u64, b: &u64) {
        *sum = self.modulus.mul_add(*a, *b, *sum);
    }
    fn power(&self, a: &u64, exponent: u64) -> u64 {
        self.modulus.power(*a, exponent)
    }
    fn dot(&self, a: &[u64], b: &[u64]) -> u64 {
        self.modulus.dot(a, b)
    }
    fn add_multiple(&self, sum: &mut [u64], factor: &u64, row: &[u64]) {
        self.modulus.add_multiple(sum, *factor, row);
    }
    fn scale(&self, row: &mut [u64], factor: &u64) {
        self.modulus.scale(row, *factor);
    }
    fn mul_polys(&self, a: &[u64], b: &[u64], limits: &Limits) -> Result<Vec<u64>> {
        // The length of two factors at which the transform becomes the fastest way, as measured. The
        // sums of products need fewer reductions when the modulus is short.
        let equal = match self.modulus.bits() {
            0..=32 => 450,
            33..=63 => 250,
            _ => 130,
        };
        // Column by column, the time grows with the product of the lengths, and otherwise with their sum.
        if 2 * a.len() * b.len() >= equal * (a.len() + b.len()) {
            multiply_mod(a, b, &self.modulus, limits)
        } else if equal == 130 {
            lists::mul_polys(self, a, b, limits)
        } else {
            lists::mul_polys_by_columns(self, a, b, limits)
        }
    }
    fn mul_matrices(
        &self,
        shape: [usize; 3],
        a: &[u64],
        b: &[u64],
        limits: &Limits,
    ) -> Result<Vec<u64>> {
        multiply_matrices(shape, a, b, &self.modulus, limits)
    }
}

impl Domain for Residues<Prime> {}
impl Field for Residues<Prime> {}
