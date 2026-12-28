//! The field with p elements, with a GPU for the products of its matrices.
#![deny(unsafe_code)]

use crate::check::{is_product, rounds};
use crate::{Gpu, product};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::Integer;
use sorrel_ring::{Domain, Field, PrimeField, Ring};
use std::sync::Arc;

/// Below this many products of entries, the processor is faster. Measured with one thread, AVX2 and the
/// GPU of a notebook from 2024: 192 rows and columns take 4.3 ms on the GPU and 1.7 ms without it, and
/// 384 take 5.1 ms and 16 ms.
const SMALL: usize = 256 * 256 * 256;

/// The field with a prime number p of elements below 2^30, whose products of large matrices are found by
/// a GPU and checked by the processor.
#[derive(Clone, Debug)]
pub struct OnGpu {
    field: PrimeField,
    gpu: Arc<Gpu>,
}

impl OnGpu {
    /// This field with this GPU, or an error if p is too large for the kernel.
    ///
    /// ```
    /// use sorrel_opencl::{Gpu, OnGpu};
    /// use sorrel_ring::PrimeField;
    /// if let Ok(gpu) = Gpu::new() {
    ///     let gpu = std::sync::Arc::new(gpu);
    ///     assert!(OnGpu::new(PrimeField::new(7)?, gpu.clone()).is_ok());
    ///     assert!(OnGpu::new(PrimeField::new(1_073_741_827)?, gpu).is_err());
    /// }
    /// # Ok::<(), sorrel_base::Error>(())
    /// ```
    pub fn new(field: PrimeField, gpu: Arc<Gpu>) -> Result<OnGpu> {
        if field.modulus().value() >= 1 << 30 {
            return Err(Error::unsupported("matrices modulo a prime of 2^30 or more on a GPU"));
        }
        Ok(OnGpu { field, gpu })
    }

    /// The same field without the GPU.
    #[must_use]
    pub fn field(&self) -> &PrimeField {
        &self.field
    }

    /// The GPU that does the work.
    #[must_use]
    pub fn gpu(&self) -> &Arc<Gpu> {
        &self.gpu
    }

    /// Whether the GPU is faster for this shape. Modulo 2 the processor has a method that beats it.
    fn is_worth_it(&self, shape: [usize; 3], entries: usize) -> bool {
        let work = shape.into_iter().fold(1, usize::saturating_mul);
        // Copying takes time for each entry, and so does every vector of the check. The GPU gained when
        // each entry was used 60 times modulo a large prime, and 170 times modulo 3.
        let each = 25 + 4 * rounds(&self.field);
        work >= SMALL.max(entries.saturating_mul(each)) && self.field.modulus().value() > 2
    }
}

/// Two GPUs of the same kind give the same answers, so the name is what counts.
impl PartialEq for OnGpu {
    fn eq(&self, other: &OnGpu) -> bool {
        self.field == other.field && self.gpu.name() == other.gpu.name()
    }
}

impl Ring for OnGpu {
    type Element = u64;

    fn zero(&self) -> u64 {
        self.field.zero()
    }
    fn one(&self) -> u64 {
        self.field.one()
    }
    fn integer(&self, n: &Integer) -> u64 {
        self.field.integer(n)
    }
    fn is_zero(&self, a: &u64) -> bool {
        self.field.is_zero(a)
    }
    fn add(&self, a: &u64, b: &u64) -> u64 {
        self.field.add(a, b)
    }
    fn sub(&self, a: &u64, b: &u64) -> u64 {
        self.field.sub(a, b)
    }
    fn negate(&self, a: &u64) -> u64 {
        self.field.negate(a)
    }
    fn mul(&self, a: &u64, b: &u64) -> u64 {
        self.field.mul(a, b)
    }
    fn divide(&self, a: &u64, b: &u64) -> Result<u64> {
        self.field.divide(a, b)
    }
    fn characteristic(&self) -> Integer {
        self.field.characteristic()
    }
    fn size(&self) -> Integer {
        self.field.size()
    }
    fn text(&self, a: &u64) -> String {
        self.field.text(a)
    }
    fn dot(&self, a: &[u64], b: &[u64]) -> u64 {
        self.field.dot(a, b)
    }
    fn add_multiple(&self, sum: &mut [u64], factor: &u64, row: &[u64]) {
        self.field.add_multiple(sum, factor, row);
    }
    fn scale(&self, row: &mut [u64], factor: &u64) {
        self.field.scale(row, factor);
    }
    fn mul_polys(&self, a: &[u64], b: &[u64], limits: &Limits) -> Result<Vec<u64>> {
        self.field.mul_polys(a, b, limits)
    }
    fn mul_matrices(
        &self,
        shape: [usize; 3],
        a: &[u64],
        b: &[u64],
        limits: &Limits,
    ) -> Result<Vec<u64>> {
        let [rows, middle, columns] = shape;
        let entries = a.len().saturating_add(b.len()).saturating_add(rows.saturating_mul(columns));
        let is_complete = rows.checked_mul(middle) == Some(a.len())
            && middle.checked_mul(columns) == Some(b.len());
        // The processor also has the errors for lists that don't fit the shape.
        if !is_complete || !self.is_worth_it(shape, entries) {
            return self.field.mul_matrices(shape, a, b, limits);
        }
        let _room = limits.room(rows.saturating_mul(columns).saturating_mul(8))?;
        let product =
            product::multiply(&self.gpu, shape, a, b, self.field.modulus().value(), limits)?;
        if !is_product(&self.field, shape, [a, b, &product], limits)? {
            let what =
                format!("products of matrices on {}, which gave a wrong one", self.gpu.name());
            return Err(Error::unsupported(what));
        }
        Ok(product)
    }
}

impl Domain for OnGpu {}
impl Field for OnGpu {}

sorrel_matrix::by_elimination!([] OnGpu);
