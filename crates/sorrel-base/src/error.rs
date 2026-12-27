//! The one error type of all crates.

use crate::Stop;
use std::fmt;

/// What every function gives that can fail.
pub type Result<T> = std::result::Result<T, Error>;

/// Why there is no answer. A function gives one of these, and never a guess or a panic.
///
/// ```
/// use sorrel_base::Error;
/// assert_eq!(Error::DivisionByZero.to_string(), "division by zero");
/// ```
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Error {
    /// Something was divided by zero.
    DivisionByZero,
    /// Something without an inverse was inverted, such as 2 modulo 4.
    NotInvertible(String),
    /// An argument makes no sense here. The text says why.
    Invalid(String),
    /// Sorrel can't do this yet. The text names what is missing.
    Unsupported(String),
    /// A limit was reached, or somebody asked to stop.
    Stopped(Stop),
}

impl Error {
    /// An argument that makes no sense.
    ///
    /// ```
    /// use sorrel_base::Error;
    /// assert_eq!(Error::invalid("a degree can't be negative").to_string(), "a degree can't be negative");
    /// ```
    pub fn invalid(why: impl Into<String>) -> Error {
        Error::Invalid(why.into())
    }

    /// A feature that is missing, by its name.
    ///
    /// ```
    /// use sorrel_base::Error;
    /// let error = Error::unsupported("matrices over QQ[x]");
    /// assert_eq!(error.to_string(), "not supported: matrices over QQ[x]");
    /// ```
    pub fn unsupported(what: impl Into<String>) -> Error {
        Error::Unsupported(what.into())
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::DivisionByZero => f.write_str("division by zero"),
            Error::NotInvertible(why) | Error::Invalid(why) => f.write_str(why),
            Error::Unsupported(what) => write!(f, "not supported: {what}"),
            Error::Stopped(stop) => stop.fmt(f),
        }
    }
}

impl std::error::Error for Error {}
