//! Limits on time, memory and threads, and a way to stop a long call from outside.
//!
//! The idea is Zorn's budget (Alexios Angel, 2026): the work itself asks now and then whether to go on.

use crate::{Error, Result};
use std::fmt;
use std::hint::black_box;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// Why a call stopped before it had an answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    /// It took too long.
    Time,
    /// It would have needed too much memory.
    Memory,
    /// The [`Interrupt`] said so.
    Interrupted,
}

impl fmt::Display for Stop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Stop::Time => "the time limit was reached",
            Stop::Memory => "there is not enough memory",
            Stop::Interrupted => "interrupted",
        })
    }
}

/// From this many bytes on, a table is tried out before it is made. That takes a few microseconds.
const LARGE: usize = 1 << 26;

/// Tells whether to stop, for a reason that has nothing to do with the work, such as Ctrl-C.
pub type Interrupt = Arc<dyn Fn() -> bool + Send + Sync>;

/// How long a call may take, how much memory it may use, and on how many threads.
///
/// Limits are always an argument. There is no setting that a function could depend on unseen.
///
/// ```
/// use sorrel_base::{Error, Limits, Stop};
/// let limits = Limits::none().with_bytes(1000);
/// assert!(limits.check().is_ok());
/// let first = limits.room(800).unwrap();
/// assert_eq!(limits.room(800).unwrap_err(), Error::Stopped(Stop::Memory));
/// drop(first);
/// assert!(limits.room(800).is_ok());
/// ```
#[derive(Clone, Default)]
pub struct Limits {
    deadline: Option<Instant>,
    /// The bytes that are allowed, and those that are taken right now.
    memory: Option<(usize, Arc<AtomicUsize>)>,
    interrupt: Option<Interrupt>,
    more_threads: usize,
}

impl Limits {
    /// No limits, and one thread.
    #[must_use]
    pub const fn none() -> Limits {
        Limits { deadline: None, memory: None, interrupt: None, more_threads: 0 }
    }

    /// Stop after this many seconds, counted from now.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// assert!(Limits::none().with_seconds(0.0).unwrap().check().is_err());
    /// assert!(Limits::none().with_seconds(-1.0).is_err());
    /// ```
    pub fn with_seconds(mut self, seconds: f64) -> Result<Limits> {
        let time = Duration::try_from_secs_f64(seconds)
            .map_err(|_| Error::invalid(format!("{seconds} is no number of seconds")))?;
        // A time that is too far away for the clock is no limit.
        self.deadline = Instant::now().checked_add(time);
        Ok(self)
    }

    /// Stop when large tables together would take more than this many bytes.
    #[must_use]
    pub fn with_bytes(mut self, bytes: usize) -> Limits {
        self.memory = Some((bytes, Arc::new(AtomicUsize::new(0))));
        self
    }

    /// Ask this function now and then, and stop if the answer is yes. The work waits for it.
    #[must_use]
    pub fn with_interrupt(mut self, interrupt: Interrupt) -> Limits {
        self.interrupt = Some(interrupt);
        self
    }

    /// Work on up to this many threads, where that helps. Zero means one.
    #[must_use]
    pub fn with_threads(mut self, threads: usize) -> Limits {
        self.more_threads = threads.saturating_sub(1);
        self
    }

    /// On how many threads the work may run, at least one.
    #[must_use]
    pub fn threads(&self) -> usize {
        self.more_threads + 1
    }

    /// Says whether to go on. This reads the clock, so ask about once in ten microseconds of work.
    #[inline]
    pub fn check(&self) -> Result<()> {
        if self.deadline.is_none() && self.interrupt.is_none() { Ok(()) } else { self.look() }
    }

    fn look(&self) -> Result<()> {
        if self.interrupt.as_ref().is_some_and(|asks| asks()) {
            return Err(Error::Stopped(Stop::Interrupted));
        }
        match self.deadline {
            Some(deadline) if Instant::now() >= deadline => Err(Error::Stopped(Stop::Time)),
            _ => Ok(()),
        }
    }

    /// Asks for memory before a large table is made. It counts as taken until the answer is dropped.
    /// Without a limit this still fails for a table that the system can't hold.
    pub fn room(&self, bytes: usize) -> Result<Room> {
        if bytes >= LARGE && !is_there(bytes) {
            return Err(Error::Stopped(Stop::Memory));
        }
        let Some((allowed, taken)) = &self.memory else { return Ok(Room(None)) };
        let mut now = taken.load(Ordering::Relaxed);
        while let Some(sum) = now.checked_add(bytes).filter(|sum| sum <= allowed) {
            match taken.compare_exchange(now, sum, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => return Ok(Room(Some((bytes, Arc::clone(taken))))),
                // Another thread was faster.
                Err(other) => now = other,
            }
        }
        Err(Error::Stopped(Stop::Memory))
    }
}

/// Whether the system would give this much memory. A program ends when it asks for more than that, so this
/// has to be known before.
fn is_there(bytes: usize) -> bool {
    let mut table: Vec<u8> = Vec::new();
    let answer = table.try_reserve_exact(bytes);
    // Without this the compiler may leave out the table, and then the answer is always yes.
    black_box(&table);
    answer.is_ok()
}

/// The answer of a function that got no limits, and that can fail for no other reason.
///
/// If that is wrong, it has to be loud. A zero in its place would be a wrong answer.
///
/// ```
/// assert_eq!(sorrel_base::unlimited(Ok(5)), 5);
/// ```
#[inline]
pub fn unlimited<T>(result: Result<T>) -> T {
    result.unwrap_or_else(|error| unreachable!("{error}, although there was no limit"))
}

impl fmt::Debug for Limits {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Limits")
            .field("deadline", &self.deadline)
            .field("bytes", &self.memory.as_ref().map(|(allowed, _)| allowed))
            .field("threads", &self.threads())
            .finish_non_exhaustive()
    }
}

/// Memory that is counted against a limit for as long as this value lives.
#[derive(Debug)]
#[must_use = "the memory only counts as taken while this value lives"]
pub struct Room(Option<(usize, Arc<AtomicUsize>)>);

impl Drop for Room {
    fn drop(&mut self) {
        if let Some((bytes, taken)) = &self.0 {
            taken.fetch_sub(*bytes, Ordering::Relaxed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicBool;

    #[test]
    fn an_interrupt_stops_the_work() {
        let flag = Arc::new(AtomicBool::new(false));
        let seen = Arc::clone(&flag);
        let limits = Limits::none().with_interrupt(Arc::new(move || seen.load(Ordering::Relaxed)));
        assert_eq!(limits.check(), Ok(()));
        flag.store(true, Ordering::Relaxed);
        assert_eq!(limits.check(), Err(Error::Stopped(Stop::Interrupted)));
    }

    #[test]
    fn a_time_that_never_comes_is_no_limit() {
        assert!(Limits::none().with_seconds(1e18).unwrap().check().is_ok());
        assert!(Limits::none().with_seconds(f64::NAN).is_err());
    }

    #[test]
    fn copies_of_a_limit_count_together() {
        let limits = Limits::none().with_bytes(10);
        let copy = limits.clone();
        let _taken = limits.room(6).unwrap();
        assert!(copy.room(6).is_err());
        assert!(copy.room(usize::MAX).is_err());
        assert!(copy.room(4).is_ok());
    }

    #[test]
    fn no_table_is_larger_than_the_memory() {
        let no_room = Error::Stopped(Stop::Memory);
        assert_eq!(Limits::none().room(usize::MAX / 2 + 1).unwrap_err(), no_room);
        #[cfg(target_pointer_width = "64")]
        assert_eq!(Limits::none().room(1 << 55).unwrap_err(), no_room);
        assert!(Limits::none().room(LARGE).is_ok());
    }

    #[test]
    fn there_is_always_one_thread() {
        assert_eq!(Limits::none().with_threads(0).threads(), 1);
        assert_eq!(Limits::none().with_threads(8).threads(), 8);
    }
}
