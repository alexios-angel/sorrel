//! The primes in a range, from the sieve of Eratosthenes in segments.

use sorrel_base::{Limits, Result, Room};
use sorrel_word::is_prime;

/// The numbers below 30 that have no factor in common with it. Byte k of a sieve stands for the eight
/// numbers 30 k + r with these r, one bit each.
const WHEEL: [u64; 8] = [1, 7, 11, 13, 17, 19, 23, 29];
/// From each of these numbers to the next one, and from 29 to 31.
const GAPS: [u64; 8] = [6, 4, 2, 4, 2, 4, 6, 2];

/// The bytes of one segment. They fit into a cache of 32 KB, with room for the rest of the work.
const SEGMENT: usize = 24 * 1024;

/// The place in [`WHEEL`] of a residue modulo 30 that has no factor in common with 30.
const fn place(r: u64) -> usize {
    let mut i = 0;
    while WHEEL[i] != r {
        i += 1;
    }
    i
}

/// For p = 30 a + WHEEL[c] and q = 30 b + WHEEL[i], entry [c][i] is the bit of p q in its byte, and
/// how many bytes more than a * GAPS[i] lie between p q and the next multiple p (q + GAPS[i]).
const STEPS: [[(u8, u8); 8]; 8] = {
    let mut steps = [[(0, 0); 8]; 8];
    let mut c = 0;
    while c < 8 {
        let mut i = 0;
        while i < 8 {
            let rest = WHEEL[c] * WHEEL[i] % 30;
            steps[c][i] = (place(rest) as u8, ((rest + WHEEL[c] * GAPS[i]) / 30) as u8);
            i += 1;
        }
        c += 1;
    }
    steps
};

/// The multiples of 7, 11 and 13 come back after 1001 bytes. Each segment starts as a copy of this
/// pattern, and only larger primes cross out their multiples one by one.
const PATTERN: [u8; 1001] = {
    let mut bytes = [0; 1001];
    let mut k = 0;
    while k < 1001 {
        let mut i = 0;
        while i < 8 {
            let n = 30 * k as u64 + WHEEL[i];
            if !n.is_multiple_of(7) && !n.is_multiple_of(11) && !n.is_multiple_of(13) {
                bytes[k] |= 1 << i;
            }
            i += 1;
        }
        k += 1;
    }
    bytes
};

/// A prime that crosses out its multiples, and where the next one is.
#[derive(Clone, Copy, Debug)]
struct Crosser {
    /// The prime divided by 30.
    tens: u32,
    /// The place of the prime modulo 30 in the wheel.
    class: u8,
    /// The place in the wheel of the next q, where the next multiple is the prime times q.
    turn: u8,
    /// The byte of the next multiple, counted from the start of the segment.
    next: u32,
}

impl Crosser {
    /// The first multiple p q at or after byte `start` with q at least p. Smaller q have a smaller
    /// prime factor, which crosses out p q already. The square of p comes before the end of the
    /// segment that starts at `start`.
    fn new(p: u64, start: u64) -> Crosser {
        let q = (30 * u128::from(start)).div_ceil(u128::from(p)).max(u128::from(p));
        let turn = WHEEL.iter().position(|&r| u128::from(r) >= q % 30).unwrap_or(0);
        let q = q / 30 * 30 + u128::from(WHEEL[turn]);
        let next = u128::from(p) * q / 30 - u128::from(start);
        let tens = (p / 30) as u32;
        Crosser { tens, class: place(p % 30) as u8, turn: turn as u8, next: next as u32 }
    }

    /// Crosses out the multiples in a segment, and moves on to the first one after it.
    #[inline]
    fn cross_out(&mut self, bytes: &mut [u8]) {
        let (tens, steps) = (self.tens as usize, &STEPS[usize::from(self.class)]);
        let (mut byte, mut turn) = (self.next as usize, usize::from(self.turn));
        while byte < bytes.len() {
            let (bit, carry) = steps[turn];
            bytes[byte] &= !(1 << bit);
            byte += tens * GAPS[turn] as usize + usize::from(carry);
            turn = (turn + 1) % 8;
        }
        self.next = (byte - bytes.len()) as u32;
        self.turn = turn as u8;
    }
}

/// The sieve of one range, one segment after the other.
struct Segments {
    /// The bytes of the current segment, filled up with zeros to whole words.
    bytes: Vec<u8>,
    /// The byte where the current segment starts, how many bytes it has, and the byte where the range
    /// ends.
    start: u64,
    length: usize,
    end: u64,
    /// The range itself, for its edges.
    low: u64,
    high: u64,
    crossers: Vec<Crosser>,
    /// The primes that cross out others, from 17 on, as far as their squares reach the range.
    source: Option<Box<Primes>>,
    /// A prime from the source whose square lies beyond the current segment.
    waiting: Option<u64>,
    /// The memory for the crossers.
    rooms: Vec<Room>,
}

impl Segments {
    fn new(low: u64, high: u64, limits: &Limits) -> Segments {
        // The largest number is high - 1, and nothing above its square root crosses anything out.
        let root = (high - 1).isqrt();
        let source = (root >= 17).then(|| Box::new(Primes::new(17, root + 1, limits)));
        Segments {
            bytes: Vec::new(),
            start: low / 30,
            length: 0,
            end: (high - 1) / 30 + 1,
            low,
            high,
            crossers: Vec::new(),
            source,
            waiting: None,
            rooms: Vec::new(),
        }
    }

    /// Sieves the next segment. Says whether there was one.
    fn advance(&mut self, limits: &Limits) -> Result<bool> {
        let start = self.start + self.length as u64;
        if start >= self.end {
            return Ok(false);
        }
        limits.check()?;
        let length = (self.end - start).min(SEGMENT as u64) as usize;
        (self.start, self.length) = (start, length);
        self.fill(length);
        self.add_crossers(limits)?;
        for crosser in &mut self.crossers {
            crosser.cross_out(&mut self.bytes[..length]);
        }
        self.mark_edges(length);
        self.bytes.resize(length.next_multiple_of(8), 0);
        Ok(true)
    }

    /// Copies the pattern of 7, 11 and 13 into the segment.
    fn fill(&mut self, length: usize) {
        self.bytes.clear();
        let mut phase = (self.start % 1001) as usize;
        while self.bytes.len() < length {
            let count = (1001 - phase).min(length - self.bytes.len());
            self.bytes.extend_from_slice(&PATTERN[phase..phase + count]);
            phase = 0;
        }
    }

    /// Adds the primes whose squares come before the end of the segment.
    fn add_crossers(&mut self, limits: &Limits) -> Result<()> {
        let Some(source) = &mut self.source else { return Ok(()) };
        let end = 30 * u128::from(self.start + self.length as u64);
        loop {
            let p = match self.waiting.take() {
                Some(p) => p,
                None => match source.next() {
                    Some(p) => p?,
                    None => return Ok(()),
                },
            };
            if u128::from(p) * u128::from(p) >= end {
                self.waiting = Some(p);
                return Ok(());
            }
            if self.crossers.len() == self.crossers.capacity() {
                let more = self.crossers.capacity().max(256);
                self.rooms.push(limits.room(more * size_of::<Crosser>())?);
                self.crossers.reserve_exact(more);
            }
            self.crossers.push(Crosser::new(p, self.start));
        }
    }

    /// Sets the bits of 7, 11 and 13, clears the one of 1, and clears all numbers outside the range.
    fn mark_edges(&mut self, length: usize) {
        if self.start == 0 {
            self.bytes[0] = (self.bytes[0] | 0b1110) & !1;
        }
        let is_inside = |k: u64, i: usize| {
            let n = 30 * u128::from(k) + u128::from(WHEEL[i]);
            n >= u128::from(self.low) && n < u128::from(self.high)
        };
        for k in [self.start, self.start + length as u64 - 1] {
            let byte = &mut self.bytes[(k - self.start) as usize];
            for i in (0..8).filter(|&i| !is_inside(k, i)) {
                *byte &= !(1 << i);
            }
        }
    }
}

/// How the numbers of a range are found.
enum Kind {
    /// By a sieve, which is fastest for most ranges.
    Sieve {
        segments: Box<Segments>,
        /// The bits that are still to come of the current word, and the byte where it starts.
        word: u64,
        base: u64,
        /// The place in the segment of the next word.
        place: usize,
    },
    /// By testing each number of the wheel, for a short range of large numbers. A sieve would need
    /// many primes for few numbers there.
    Tests { next: u64, high: u64 },
    /// After the end, or after an error.
    Done,
}

/// The primes of a range in their order, from a sieve of Eratosthenes in segments.
///
/// Each segment is a copy of the multiples of 7, 11 and 13, and covers 30 numbers with a byte, one bit
/// for each number without a factor in common with 30. Only primes from 17 on cross out multiples one
/// by one, from their squares on. A short range of large numbers tests each of its numbers instead.
/// An error ends the primes, after it was given.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_prime::Primes;
/// let primes: Vec<u64> = Primes::new(10, 40, &Limits::none()).map(Result::unwrap).collect();
/// assert_eq!(primes, [11, 13, 17, 19, 23, 29, 31, 37]);
/// ```
pub struct Primes {
    /// The primes 2, 3 and 5 of the range, which the wheel leaves out, the largest first.
    small: Vec<u64>,
    kind: Kind,
    limits: Limits,
}

impl Primes {
    /// The primes p with `low <= p < high`.
    #[must_use]
    pub fn new(low: u64, high: u64, limits: &Limits) -> Primes {
        let small = [5, 3, 2].into_iter().filter(|p| (low..high).contains(p)).collect();
        let limits = limits.clone();
        let low = low.max(7);
        if low >= high {
            return Primes { small, kind: Kind::Done, limits };
        }
        // Sieving needs the primes up to the square root, and testing costs about a hundred times as
        // much for each number.
        let root = (high - 1).isqrt();
        let kind = if high - low < root / 64 || root > 1 << 28 {
            Kind::Tests { next: low, high }
        } else {
            let segments = Box::new(Segments::new(low, high, &limits));
            Kind::Sieve { segments, word: 0, base: 0, place: 0 }
        };
        Primes { small, kind, limits }
    }

    /// The next prime, if there is one before the end.
    fn find(&mut self) -> Result<Option<u64>> {
        match &mut self.kind {
            Kind::Sieve { segments, word, base, place } => {
                Primes::sift(segments, [word, base], place, &self.limits)
            }
            Kind::Tests { next, high } => Primes::test(next, *high, &self.limits),
            Kind::Done => Ok(None),
        }
    }

    /// The next set bit of the sieve.
    fn sift(
        segments: &mut Segments,
        [word, base]: [&mut u64; 2],
        place: &mut usize,
        limits: &Limits,
    ) -> Result<Option<u64>> {
        while *word == 0 {
            if *place == segments.bytes.len() && !Primes::next_segment(segments, place, limits)? {
                return Ok(None);
            }
            let bytes = &segments.bytes[*place..*place + 8];
            *word = bytes.iter().rev().fold(0, |word, &byte| word << 8 | u64::from(byte));
            *base = segments.start + *place as u64;
            *place += 8;
        }
        let bit = word.trailing_zeros();
        *word &= *word - 1;
        Ok(Some(30 * (*base + u64::from(bit / 8)) + WHEEL[(bit % 8) as usize]))
    }

    /// Sieves the next segment, and starts at its first byte. Says whether there was one.
    fn next_segment(segments: &mut Segments, place: &mut usize, limits: &Limits) -> Result<bool> {
        *place = 0;
        segments.advance(limits)
    }

    /// The next number of the wheel that is prime.
    fn test(next: &mut u64, high: u64, limits: &Limits) -> Result<Option<u64>> {
        limits.check()?;
        while *next < high {
            let n = *next;
            let turn = WHEEL.iter().position(|&r| r >= n % 30).unwrap_or(0);
            // Above the last number of the wheel below 2^64 there is none.
            let Some(candidate) = (n - n % 30).checked_add(WHEEL[turn]) else { break };
            *next = candidate.saturating_add(1);
            if candidate < high && is_prime(candidate) {
                return Ok(Some(candidate));
            }
        }
        *next = high;
        Ok(None)
    }
}

impl Iterator for Primes {
    type Item = Result<u64>;

    fn next(&mut self) -> Option<Result<u64>> {
        if let Some(p) = self.small.pop() {
            return Some(Ok(p));
        }
        let found = self.find();
        if !matches!(found, Ok(Some(_))) {
            self.kind = Kind::Done;
        }
        found.transpose()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The primes below a bound, by trial division.
    fn slow(low: u64, high: u64) -> Vec<u64> {
        (low..high)
            .filter(|&n| n > 1 && (2..).take_while(|d| d * d <= n).all(|d| n % d != 0))
            .collect()
    }

    fn primes(low: u64, high: u64) -> Vec<u64> {
        Primes::new(low, high, &Limits::none()).map(Result::unwrap).collect()
    }

    #[test]
    fn small_ranges_with_all_edges() {
        for low in 0..70 {
            for high in low..200 {
                assert_eq!(primes(low, high), slow(low, high), "{low}..{high}");
            }
        }
    }

    #[test]
    fn several_segments_and_large_primes() {
        let low = 30 * SEGMENT as u64 - 1000;
        let high = 30 * 3 * SEGMENT as u64 + 7;
        assert_eq!(primes(low, high), slow(low, high));
        let count = Primes::new(0, 10_000_000, &Limits::none()).count();
        assert_eq!(count, 664_579);
    }

    #[test]
    fn large_numbers_are_tested_or_sieved() {
        let top = u64::MAX - 1000;
        let near_top: Vec<u64> = (top..=u64::MAX).filter(|&n| is_prime(n)).collect();
        assert_eq!(primes(top, u64::MAX), near_top);
        // Both ways for the same range, which is long enough to be sieved.
        let low = 1 << 40;
        let sieved = primes(low, low + 3_000_000);
        let tested: Vec<u64> = (low..low + 3_000_000).filter(|&n| is_prime(n)).collect();
        assert_eq!(sieved, tested);
    }

    #[test]
    fn limits_stop_the_primes() {
        let limits = Limits::none().with_seconds(0.0).unwrap();
        let mut primes = Primes::new(100, 1_000_000, &limits);
        assert!(primes.next().unwrap().is_err());
        assert!(primes.next().is_none());
    }
}
