//! Sieving one polynomial over -M <= x < M, in blocks that fit a small cache.
//!
//! Every byte of a block holds an estimate of the bits of the primes that divide g(x), counted up
//! from a filling value, so that a byte with its top bit set is a candidate for a smooth value. The
//! estimates are rounded logarithms, so a candidate is only checked by dividing afterwards.

use super::base::Base;
use super::poly::{NONE, Poly};
use sorrel_base::{Limits, Result, Room};

/// The bytes of a block, chosen to stay inside a 32 KB cache together with the positions.
pub(super) const BLOCK: usize = 24 * 1024;

/// Finds the bytes whose top bit is set, eight at a time.
const TOPS: u64 = 0x8080_8080_8080_8080;

/// One block of the sieve, and where each prime hits it next.
pub(super) struct Sieve {
    block: Vec<u8>,
    positions: Vec<[u32; 2]>,
    candidates: Vec<u32>,
    fill: u8,
    _room: Room,
}

impl Sieve {
    /// Space for a block, where bytes start at `fill`.
    pub(super) fn new(base: &Base, fill: u8, limits: &Limits) -> Result<Sieve> {
        let room = limits.room(BLOCK + 12 * base.primes.len())?;
        let positions = vec![NONE; base.primes.len()];
        Ok(Sieve { block: vec![fill; BLOCK], positions, candidates: Vec::new(), fill, _room: room })
    }

    /// Begins the interval of a polynomial at its roots.
    pub(super) fn start(&mut self, poly: &Poly) {
        self.positions.copy_from_slice(&poly.roots);
    }

    /// The position of one candidate of the last block.
    pub(super) fn candidate(&self, index: usize) -> u32 {
        self.candidates[index]
    }

    /// Sieves the next `width` bytes of the interval with the primes from `first` on, and counts
    /// the candidates among them, whose positions begin at `start`.
    pub(super) fn block(&mut self, base: &Base, first: usize, start: u32, width: u32) -> usize {
        let Sieve { block, positions, candidates, fill, .. } = self;
        let block = &mut block[..width as usize];
        block.fill(*fill);
        for (i, roots) in positions.iter_mut().enumerate().skip(first) {
            if *roots != NONE {
                let (p, log) = (base.primes[i], base.logs[i]);
                roots.iter_mut().for_each(|r| *r = add_log(block, *r, p, log, width));
            }
        }
        collect(block, candidates, start);
        candidates.len()
    }
}

/// Finds the bytes whose top bit is set, eight at a time, and writes their positions.
fn collect(block: &[u8], candidates: &mut Vec<u32>, start: u32) {
    candidates.clear();
    for (j, bytes) in block.as_chunks::<8>().0.iter().enumerate() {
        if u64::from_le_bytes(*bytes) & TOPS != 0 {
            let found = (0..8).filter(|&b| bytes[b] >= 128);
            candidates.extend(found.map(|b| start + 8 * j as u32 + b as u32));
        }
    }
}

/// Counts the logarithm of a prime into every byte that it divides, and gives its next position in
/// the interval, counted from the end of this block.
fn add_log(block: &mut [u8], mut r: u32, p: u32, log: u8, width: u32) -> u32 {
    while r < width {
        // A sum over 255 would only make the sieve miss or offer a value, which is checked anyway.
        block[r as usize] = block[r as usize].wrapping_add(log);
        r += p;
    }
    r - width
}
