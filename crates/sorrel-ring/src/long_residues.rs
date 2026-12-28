//! Integers modulo a number of any size.

use crate::residues::{Any, Kind, Prime};
use crate::ring::{Domain, Field, Ring};
use crate::{integer_lists, lists};
use sorrel_base::{Error, Limits, Result, unlimited};
use sorrel_int::Integer;
use sorrel_word::is_prime;
use std::marker::PhantomData;
use std::sync::Arc;

/// The integers modulo a number of any size. An element is an integer from 0 up to the modulus.
///
/// For a modulus of one word, [`Residues`](crate::Residues) is faster.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LongResidues<K> {
    modulus: Arc<Integer>,
    kind: PhantomData<K>,
}

/// The integers modulo any number.
pub type LongResiduesModN = LongResidues<Any>;
/// The field with a prime number of elements.
pub type LongPrimeField = LongResidues<Prime>;

impl LongResidues<Any> {
    /// The integers modulo `n`, which has to be above 0.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// use sorrel_ring::{LongResiduesModN, Ring};
    /// let ring = LongResiduesModN::new(Integer::from(10).power(30)).unwrap();
    /// assert_eq!(ring.negate(&Integer::ONE), Integer::from(10).power(30) - 1);
    /// ```
    pub fn new(n: Integer) -> Result<LongResidues<Any>> {
        if n.is_zero() {
            return Err(Error::DivisionByZero);
        }
        if n.is_negative() {
            return Err(Error::invalid("a modulus has to be above zero"));
        }
        Ok(LongResidues { modulus: Arc::new(n), kind: PhantomData })
    }
}

impl LongResidues<Prime> {
    /// The field with `p` elements, where the caller answers for it that `p` is prime. A number that fails
    /// a quick test is refused all the same.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// use sorrel_ring::{LongPrimeField, Ring};
    /// let p = Integer::from(2).power(127) - 1;
    /// let field = LongPrimeField::trusting(p.clone()).unwrap();
    /// assert_eq!(field.inverse(&Integer::from(2)), Ok((p + 1).exact_quotient(&Integer::from(2))));
    /// assert!(LongPrimeField::trusting(Integer::from(2).power(127) + 1).is_err());
    /// ```
    pub fn trusting(p: Integer) -> Result<LongResidues<Prime>> {
        let may_be_prime = match p.to_u64() {
            Some(word) => is_prime(word),
            None => {
                let two = Integer::from(2);
                !p.is_negative()
                    && !p.is_even()
                    && two.power_mod(&(&p - 1), &p, &Limits::none())?.is_one()
            }
        };
        if !may_be_prime {
            return Err(Error::invalid(format!("{p} is not a prime number")));
        }
        Ok(LongResidues { modulus: Arc::new(p), kind: PhantomData })
    }

    /// The same numbers, without the knowledge that they are a field.
    #[must_use]
    pub fn forget_prime(&self) -> LongResidues<Any> {
        LongResidues { modulus: Arc::clone(&self.modulus), kind: PhantomData }
    }
}

impl<K: Kind> LongResidues<K> {
    /// The modulus.
    #[must_use]
    pub fn modulus(&self) -> &Integer {
        &self.modulus
    }

    fn reduce(&self, a: &Integer) -> Integer {
        // The modulus is never zero.
        unlimited(a.div_rem(&self.modulus)).1
    }
}

impl<K: Kind> Ring for LongResidues<K> {
    type Element = Integer;

    fn zero(&self) -> Integer {
        Integer::ZERO
    }
    fn one(&self) -> Integer {
        self.reduce(&Integer::ONE)
    }
    fn integer(&self, n: &Integer) -> Integer {
        self.reduce(n)
    }
    fn is_zero(&self, a: &Integer) -> bool {
        a.is_zero()
    }
    fn add(&self, a: &Integer, b: &Integer) -> Integer {
        let sum = a + b;
        if sum >= *self.modulus { sum - &*self.modulus } else { sum }
    }
    fn sub(&self, a: &Integer, b: &Integer) -> Integer {
        let difference = a - b;
        if difference.is_negative() { difference + &*self.modulus } else { difference }
    }
    fn negate(&self, a: &Integer) -> Integer {
        if a.is_zero() { Integer::ZERO } else { &*self.modulus - a }
    }
    fn mul(&self, a: &Integer, b: &Integer) -> Integer {
        self.reduce(&(a * b))
    }
    fn divide(&self, a: &Integer, b: &Integer) -> Result<Integer> {
        Ok(self.mul(a, &b.inverse_mod(&self.modulus)?))
    }
    fn power_within(&self, a: &Integer, exponent: u64, limits: &Limits) -> Result<Integer> {
        self.power_long(a, &exponent.into(), limits)
    }
    fn power_long(&self, a: &Integer, exponent: &Integer, limits: &Limits) -> Result<Integer> {
        a.power_mod(exponent, &self.modulus, limits)
    }
    fn characteristic(&self) -> Integer {
        (*self.modulus).clone()
    }
    fn size(&self) -> Integer {
        self.characteristic()
    }
    fn text(&self, a: &Integer) -> String {
        a.to_string()
    }
    fn add_product(&self, sum: &mut Integer, a: &Integer, b: &Integer) {
        sum.add_product(a, b);
        *sum = self.reduce(sum);
    }
    fn dot(&self, a: &[Integer], b: &[Integer]) -> Integer {
        self.reduce(&Integer::dot(a, b))
    }
    fn mul_polys(&self, a: &[Integer], b: &[Integer], limits: &Limits) -> Result<Vec<Integer>> {
        let product = integer_lists::mul_polys(a, b, limits)?;
        Ok(product.iter().map(|x| self.reduce(x)).collect())
    }
    fn mul_matrices(
        &self,
        shape: [usize; 3],
        a: &[Integer],
        b: &[Integer],
        limits: &Limits,
    ) -> Result<Vec<Integer>> {
        lists::mul_matrices(self, shape, a, b, limits)
    }
}

impl Domain for LongResidues<Prime> {}
impl Field for LongResidues<Prime> {}
