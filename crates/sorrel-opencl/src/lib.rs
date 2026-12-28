//! Products of matrices modulo a prime below 2^30 on a GPU.
//!
//! [`OnGpu`] is the field with p elements, and only its products of large matrices are different:
//! determinants, inverses and equations are made of such products, so they get faster too. The program
//! for the GPU is written by `tools/kernels.py` from the same kernel as the one for the processor. A GPU
//! and its driver are a lot of code from others, so every product is checked before anybody sees it.
//!
//! The driver is opened when [`Gpu::new`] is called. Nothing has to be there to compile or link this.
//!
//! ```
//! use sorrel_base::Limits;
//! use sorrel_opencl::{Gpu, OnGpu};
//! use sorrel_ring::{PrimeField, Ring};
//! use std::sync::Arc;
//!
//! // Without a GPU, this is an error that says so.
//! if let Ok(gpu) = Gpu::new() {
//!     let field = OnGpu::new(PrimeField::new(1_073_741_789)?, Arc::new(gpu))?;
//!     let ones = vec![1; 300 * 300];
//!     let product = field.mul_matrices([300, 300, 300], &ones, &ones, &Limits::none())?;
//!     assert_eq!(product, vec![300; 300 * 300]);
//! }
//! # Ok::<(), sorrel_base::Error>(())
//! ```
#![deny(unsafe_code)]

mod check;
// The one file that may have unsafe code, because it calls C.
#[allow(unsafe_code)]
mod driver;
mod field;
mod product;

pub use driver::Gpu;
pub use field::OnGpu;
