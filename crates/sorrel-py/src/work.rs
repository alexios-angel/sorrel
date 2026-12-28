//! Calls that may take long: other threads of Python run meanwhile, Ctrl-C works, and there may be limits.
//!
//! That the work itself asks Python for signals now and then is an idea from Zorn's
//! `crates/zorn-py/src/solver.rs` (Copyright 2026 Alexios Angel, Apache-2.0 WITH LLVM-exception).

use crate::errors::Failure;
use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use pyo3::types::PyDict;
use sorrel_base::{Limits, Result};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

/// Python runs what belongs to a signal only when it is asked to. More often than this isn't needed.
const BETWEEN_LOOKS: Duration = Duration::from_millis(50);

/// Reads `seconds=`, `megabytes=` and `threads=`.
pub fn read_limits(options: Option<&Bound<'_, PyDict>>) -> PyResult<Limits> {
    let mut limits = Limits::none();
    for (name, value) in options.into_iter().flatten() {
        if value.is_none() {
            continue;
        }
        limits = match name.extract::<String>()?.as_str() {
            "seconds" => limits.with_seconds(value.extract()?).map_err(Failure)?,
            "megabytes" => limits.with_bytes((value.extract::<f64>()? * 1e6) as usize),
            "threads" => limits.with_threads(value.extract()?),
            other => {
                let why = format!(
                    "there is no argument {other:?}; the limits are seconds, megabytes and threads"
                );
                return Err(PyTypeError::new_err(why));
            }
        };
    }
    Ok(limits)
}

/// Does the work without holding on to Python, so that other threads can go on. It looks for signals now
/// and then, and raises what they raise, such as `KeyboardInterrupt`.
pub fn run<T: Send>(
    py: Python<'_>,
    limits: Limits,
    work: impl FnOnce(&Limits) -> Result<T> + Send,
) -> PyResult<T> {
    let raised = Arc::new(Mutex::new((Instant::now(), None)));
    let shared = Arc::clone(&raised);
    let limits = limits.with_interrupt(Arc::new(move || {
        let mut state = shared.lock().unwrap_or_else(PoisonError::into_inner);
        if state.1.is_none() && state.0.elapsed() >= BETWEEN_LOOKS {
            state.1 = Python::attach(|py| py.check_signals()).err();
            state.0 = Instant::now();
        }
        state.1.is_some()
    }));
    let result = py.detach(|| work(&limits));
    match raised.lock().unwrap_or_else(PoisonError::into_inner).1.take() {
        Some(error) => Err(error),
        None => Ok(result.map_err(Failure)?),
    }
}

/// The same for work that is short most of the time. Then letting go of Python would take longer.
pub fn run_if_long<T: Send>(
    py: Python<'_>,
    is_long: bool,
    work: impl FnOnce(&Limits) -> Result<T> + Send,
) -> PyResult<T> {
    if is_long {
        run(py, Limits::none(), work)
    } else {
        Ok(work(&Limits::none()).map_err(Failure)?)
    }
}
