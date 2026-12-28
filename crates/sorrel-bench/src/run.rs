//! Times the work and shortens the answers, in the same way as `benchmarks/judges/flint.c`.

use sorrel_int::{Fraction, Integer};
use std::time::{Duration, Instant};

const START: u64 = 0xcbf2_9ce4_8422_2325;

/// What is known about the answer to one question.
pub struct Run {
    budget: Duration,
    pub best: f64,
    pub peak_memory: u64,
    hash: u64,
    /// The hashes of finished parts, which may come in any order.
    total: u64,
}

impl Run {
    pub fn new(budget: Duration) -> Run {
        Run { budget, best: f64::INFINITY, peak_memory: 0, hash: START, total: 0 }
    }

    /// Runs the work again and again until the time is used up. Short work runs in groups, so that
    /// reading the clock doesn't count.
    pub fn time(&mut self, mut work: impl FnMut()) {
        // Tells the kernel to forget the peak so far. Without it the peak is only too high.
        let _ = std::fs::write("/proc/self/clear_refs", "5");
        let end = Instant::now() + self.budget;
        let mut group = 1u32;
        loop {
            let start = Instant::now();
            for _ in 0..group {
                work();
            }
            let taken = start.elapsed();
            if taken < Duration::from_micros(50) {
                group *= 2;
            } else {
                self.best = self.best.min(taken.as_secs_f64() / f64::from(group));
            }
            if start + taken >= end && self.best.is_finite() {
                break;
            }
        }
        self.peak_memory = peak_memory();
    }

    pub fn put_word(&mut self, word: u64) {
        self.hash = (self.hash ^ word).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        self.hash ^= self.hash >> 32;
    }

    pub fn put_number(&mut self, x: u64) {
        self.put_integer(&Integer::from(x));
    }

    /// An integer goes in as twice its length plus its sign, and then its digits.
    pub fn put_integer(&mut self, x: &Integer) {
        x.with_digits(|is_negative, digits| {
            self.put_word(2 * digits.len() as u64 + u64::from(is_negative));
            digits.iter().for_each(|&digit| self.put_word(digit));
        });
    }

    pub fn put_fraction(&mut self, x: &Fraction) {
        self.put_integer(x.numerator());
        self.put_integer(x.denominator());
    }

    /// Ends a part whose place among the others doesn't matter, such as a factor, with its exponent.
    pub fn end_part(&mut self, exponent: u64) {
        self.put_number(exponent);
        self.total = self.total.wrapping_add(self.hash);
        self.hash = START;
    }

    pub fn put_text(&mut self, text: &str) {
        text.bytes().for_each(|byte| self.put_word(u64::from(byte)));
    }

    /// The hash of the parts that `work` puts in, apart from the parts so far, as `hash_of_terms` in
    /// the judge has it for one factor.
    pub fn hash_of_parts(&mut self, work: impl FnOnce(&mut Run)) -> u64 {
        let before = std::mem::take(&mut self.total);
        work(self);
        std::mem::replace(&mut self.total, before)
    }

    pub fn answer(&self) -> String {
        format!("{:016x}", self.hash.wrapping_add(self.total))
    }
}

/// In KiB, or 0 on a system that doesn't tell.
fn peak_memory() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let line = status.lines().find_map(|line| line.strip_prefix("VmHWM:"));
    line.and_then(|line| line.trim().trim_end_matches(" kB").parse().ok()).unwrap_or(0)
}
