//! Reads the files that `benchmarks/questions.py` writes.

use sorrel_int::{Fraction, Integer};
use std::io;
use std::path::Path;

/// A list of numbers that all take the same number of bytes, lowest byte first.
#[derive(Default)]
struct Argument {
    width: usize,
    data: Vec<u8>,
}

/// An operation and its arguments.
pub struct Question {
    pub operation: String,
    arguments: Vec<Argument>,
}

fn word(bytes: &[u8]) -> u64 {
    bytes.iter().rev().fold(0, |word, &byte| word << 8 | u64::from(byte))
}

/// The first bytes of what is left, or an error if the file is too short.
fn take<'a>(rest: &mut &'a [u8], count: usize) -> io::Result<&'a [u8]> {
    let (first, others) = rest.split_at_checked(count).ok_or(io::ErrorKind::UnexpectedEof)?;
    *rest = others;
    Ok(first)
}

/// A number in two's complement.
fn integer(bytes: &[u8]) -> Integer {
    let digits: Vec<u64> = bytes.chunks(8).map(word).collect();
    let is_negative = bytes.last().is_some_and(|&byte| byte >= 128);
    let size = Integer::from_digits(false, &digits);
    if is_negative { size - (&Integer::ONE << (8 * bytes.len())) } else { size }
}

impl Question {
    pub fn read(path: &Path) -> io::Result<Question> {
        let bytes = std::fs::read(path)?;
        let mut rest = &bytes[..];
        let operation = String::from_utf8_lossy(take(&mut rest, 32)?);
        let operation = operation.trim_end_matches('\0').to_string();
        let count = word(take(&mut rest, 8)?);
        let mut arguments = Vec::new();
        for _ in 0..count {
            let numbers = word(take(&mut rest, 8)?) as usize;
            let width = word(take(&mut rest, 8)?) as usize;
            let data = take(&mut rest, (numbers * width).next_multiple_of(8))?;
            arguments.push(Argument { width, data: data[..numbers * width].to_vec() });
        }
        Ok(Question { operation, arguments })
    }

    /// The numbers of an argument as bytes. They are given away, so that they don't count as memory
    /// that the answer needs.
    fn numbers<T>(&mut self, i: usize, read: impl Fn(&[u8]) -> T) -> Vec<T> {
        let argument = self.arguments.get_mut(i).map(std::mem::take).unwrap_or_default();
        argument.data.chunks_exact(argument.width.max(1)).map(read).collect()
    }

    pub fn words(&mut self, i: usize) -> Vec<u64> {
        self.numbers(i, word)
    }

    pub fn integers(&mut self, i: usize) -> Vec<Integer> {
        self.numbers(i, integer)
    }

    /// The first number of an argument.
    pub fn integer(&mut self, i: usize) -> Integer {
        self.integers(i).swap_remove(0)
    }

    /// Two arguments after each other, with the numerators and the denominators.
    pub fn fractions(&mut self, i: usize) -> Vec<Fraction> {
        let above = self.integers(i);
        let below = self.integers(i + 1);
        above.into_iter().zip(below).map(|(a, b)| Fraction::new(a, b).unwrap()).collect()
    }
}
