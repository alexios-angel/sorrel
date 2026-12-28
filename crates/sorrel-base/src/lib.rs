//! What all of Sorrel shares: errors, and limits on time, memory and threads.
#![forbid(unsafe_code)]

mod error;
mod limits;
mod random;

pub use error::{Error, Result};
pub use limits::{Interrupt, Limits, Room, Stop, unlimited};
pub use random::Random;
