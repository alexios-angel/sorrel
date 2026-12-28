//! The class for GPUs.

use crate::errors::Failure;
use pyo3::prelude::*;
use std::sync::Arc;

/// The GPU of this computer, for products of large matrices modulo a prime below 2**30.
///
/// Without a GPU or its OpenCL driver, this raises `Unsupported`. Each product that the GPU finds is
/// checked by the processor. Small products and everything else stay on the processor.
///
/// >>> from sorrel import GF, Gpu, Matrix, Unsupported
/// >>> try:
/// ...     field = GF(1_000_003).on(Gpu())
/// ... except Unsupported:
/// ...     field = GF(1_000_003)
/// >>> m = Matrix(field, [[1, 2], [3, 4]])
/// >>> print(m * m)
/// Matrix([[7, 10], [15, 22]])
#[pyclass(name = "Gpu", module = "sorrel", frozen)]
pub struct PyGpu(pub Arc<sorrel_opencl::Gpu>);

#[pymethods]
impl PyGpu {
    #[new]
    fn new(py: Python<'_>) -> PyResult<PyGpu> {
        // The driver compiles the program for the GPU, and other threads can work meanwhile.
        let gpu = py.detach(sorrel_opencl::Gpu::new).map_err(Failure)?;
        Ok(PyGpu(Arc::new(gpu)))
    }

    /// What its maker calls it.
    #[getter]
    fn name(&self) -> &str {
        self.0.name()
    }

    fn __repr__(&self) -> &'static str {
        "Gpu()"
    }
}
