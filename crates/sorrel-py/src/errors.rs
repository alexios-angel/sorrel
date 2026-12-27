//! Python's exceptions for Sorrel's errors.

use pyo3::exceptions::{PyException, PyKeyboardInterrupt, PyValueError, PyZeroDivisionError};
use pyo3::prelude::*;
use sorrel_base::{Error, Stop};

pyo3::create_exception!(
    sorrel,
    Unsupported,
    pyo3::exceptions::PyNotImplementedError,
    "Sorrel can't do this yet. The message names what is missing."
);
pyo3::create_exception!(
    sorrel,
    LimitReached,
    PyException,
    "A limit on time or memory was reached before there was an answer."
);

/// An error on its way to Python.
pub struct Failure(pub Error);

impl From<Error> for Failure {
    fn from(error: Error) -> Failure {
        Failure(error)
    }
}

impl From<Failure> for PyErr {
    fn from(Failure(error): Failure) -> PyErr {
        let text = error.to_string();
        match error {
            Error::DivisionByZero => PyZeroDivisionError::new_err(text),
            Error::NotInvertible(_) | Error::Invalid(_) => PyValueError::new_err(text),
            Error::Unsupported(_) => Unsupported::new_err(text),
            Error::Stopped(Stop::Interrupted) => PyKeyboardInterrupt::new_err(()),
            Error::Stopped(Stop::Time | Stop::Memory) => LimitReached::new_err(text),
        }
    }
}
