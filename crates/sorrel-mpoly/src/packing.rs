//! Several small numbers in one word.

use sorrel_base::{Error, Result};

/// How the fields of a monomial lie in words of 64 bits.
///
/// The first field takes the highest bits of the first word, so that comparing words compares the fields one
/// after the other. The top bit of each field stays 0. Then monomials are multiplied by adding their words,
/// and this bit shows when a sum gets too large, or a difference too small (Monagan and Pearce, "Polynomial
/// division using dynamic arrays, heaps, and packed exponent vectors", 2007).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Packing {
    fields: usize,
    per_word: usize,
    bits: usize,
    /// The top bit of each field.
    pub guard: u64,
}

impl Packing {
    /// The packing that puts this many fields into this many words.
    pub fn with_words(fields: usize, words: usize) -> Packing {
        let per_word = fields.div_ceil(words);
        let bits = 64 / per_word;
        let guard = (0..per_word).fold(0, |guard, slot| guard | 1 << (bits * slot + bits - 1));
        Packing { fields, per_word, bits, guard }
    }

    /// The packing with the fewest words that has room for this number in each field.
    pub fn for_number(fields: usize, largest: u64) -> Result<Packing> {
        let bits = (65 - largest.leading_zeros() as usize).max(2);
        if bits > 64 {
            return Err(Error::unsupported("exponents from 2^63 on"));
        }
        Ok(Packing::with_words(fields, fields.div_ceil(64 / bits)))
    }

    /// The next packing with more room for each field.
    pub fn wider(&self) -> Result<Packing> {
        Packing::for_number(self.fields, 1 << (self.bits - 1))
    }

    /// How many words a monomial takes.
    pub fn words(&self) -> usize {
        self.fields.div_ceil(self.per_word)
    }

    /// Whether each field has a whole word. Only then a sum of fields may get too large for a word.
    pub fn is_widest(&self) -> bool {
        self.per_word == 1
    }

    /// How far to the left the field in this place of a word is.
    fn shift(&self, slot: usize) -> usize {
        self.bits * (self.per_word - 1 - slot)
    }

    /// Appends the words of a monomial. The numbers have to fit.
    pub fn pack(&self, fields: &[u64], out: &mut Vec<u64>) {
        for fields in fields.chunks(self.per_word) {
            let slots = fields.iter().enumerate();
            out.push(slots.fold(0, |word, (slot, field)| word | field << self.shift(slot)));
        }
    }

    /// Writes the fields of a monomial.
    pub fn unpack(&self, words: &[u64], fields: &mut [u64]) {
        let mask = u64::MAX >> (64 - self.bits);
        for (word, fields) in words.iter().zip(fields.chunks_mut(self.per_word)) {
            for (slot, field) in fields.iter_mut().enumerate() {
                *field = word >> self.shift(slot) & mask;
            }
        }
    }

    /// The largest number in each field of all these monomials.
    pub fn largest(&self, monomials: &[u64]) -> Vec<u64> {
        let mut words = vec![0; self.words()];
        for monomial in monomials.chunks_exact(self.words()) {
            for (top, word) in words.iter_mut().zip(monomial) {
                *top = self.larger(*top, *word);
            }
        }
        let mut fields = vec![0; self.fields];
        self.unpack(&words, &mut fields);
        fields
    }

    /// The larger number in each field of two words.
    fn larger(&self, a: u64, b: u64) -> u64 {
        // The top bit of a field stays when the number in `a` is at least the one in `b`.
        let stays = ((a | self.guard) - b) & self.guard;
        let mask = stays - (stays >> (self.bits - 1));
        a & mask | b & !mask
    }

    /// The same monomials in another packing with room for them.
    pub fn repack(&self, monomials: &[u64], to: &Packing) -> Vec<u64> {
        let mut fields = vec![0; self.fields];
        let mut out = Vec::with_capacity(monomials.len() / self.words() * to.words());
        for monomial in monomials.chunks_exact(self.words()) {
            self.unpack(monomial, &mut fields);
            to.pack(&fields, &mut out);
        }
        out
    }
}

/// A monomial as a value of its own, for a heap. All monomials there have the same packing.
pub(crate) trait Packed: Ord + Clone {
    /// The monomial with these words.
    fn read(words: &[u64]) -> Self;
    /// Appends the words.
    fn write(&self, out: &mut Vec<u64>);
    /// The product.
    fn times(&self, other: &Self) -> Self;
    /// Whether a field needs its top bit, the guard, so that no other monomial can be added.
    fn is_too_large(&self, guard: u64) -> bool;
    /// The quotient, if no field gets below zero.
    fn over(&self, other: &Self, guard: u64) -> Option<Self>;
}

impl Packed for u64 {
    fn read(words: &[u64]) -> u64 {
        words[0]
    }
    fn write(&self, out: &mut Vec<u64>) {
        out.push(*self);
    }
    #[inline]
    fn times(&self, other: &u64) -> u64 {
        self + other
    }
    #[inline]
    fn is_too_large(&self, guard: u64) -> bool {
        self & guard != 0
    }
    #[inline]
    fn over(&self, other: &u64, guard: u64) -> Option<u64> {
        // The top bit of a field stays when nothing had to be borrowed from it.
        let difference = (self | guard) - other;
        (difference & guard == guard).then_some(difference & !guard)
    }
}

impl Packed for u128 {
    fn read(words: &[u64]) -> u128 {
        u128::from(words[0]) << 64 | u128::from(words[1])
    }
    fn write(&self, out: &mut Vec<u64>) {
        out.extend([(self >> 64) as u64, *self as u64]);
    }
    #[inline]
    fn times(&self, other: &u128) -> u128 {
        self + other
    }
    #[inline]
    fn is_too_large(&self, guard: u64) -> bool {
        ((self >> 64) as u64 | *self as u64) & guard != 0
    }
    #[inline]
    fn over(&self, other: &u128, guard: u64) -> Option<u128> {
        let guard = u128::from(guard) << 64 | u128::from(guard);
        let difference = (self | guard) - other;
        (difference & guard == guard).then_some(difference & !guard)
    }
}

impl Packed for Vec<u64> {
    fn read(words: &[u64]) -> Vec<u64> {
        words.to_vec()
    }
    fn write(&self, out: &mut Vec<u64>) {
        out.extend(self);
    }
    fn times(&self, other: &Vec<u64>) -> Vec<u64> {
        self.iter().zip(other).map(|(a, b)| a + b).collect()
    }
    fn is_too_large(&self, guard: u64) -> bool {
        self.iter().any(|word| word & guard != 0)
    }
    fn over(&self, other: &Vec<u64>, guard: u64) -> Option<Vec<u64>> {
        self.iter().zip(other).map(|(a, b)| a.over(b, guard)).collect()
    }
}
