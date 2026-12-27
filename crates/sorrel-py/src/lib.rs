//! What Python sees of Sorrel. This is the only crate that knows Python.

mod errors;

use pyo3::prelude::*;

/// The compiled half of the package.
#[pymodule]
mod _native {
    #[pymodule_export]
    use crate::errors::{LimitReached, Unsupported};
}
