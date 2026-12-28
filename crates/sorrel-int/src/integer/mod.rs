//! Integers of any size.

mod arithmetic;
mod convert;
mod divide;
mod factors;
mod power;
mod root;
mod text;

use crate::digits::{self, compare, trim};
use Number::{Large, Small};
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

/// An integer of any size.
///
/// It takes 16 bytes when it fits into an `i64`, and one block of memory more when it doesn't. The
/// operators `+`, `-` and `*` work on numbers and on references to them.
///
/// ```
/// use sorrel_int::Integer;
/// let a = Integer::from(10).power(20);
/// assert_eq!((&a + 1).to_string(), "100000000000000000001");
/// assert_eq!(&a * &a, Integer::from(10).power(40));
/// ```
#[derive(Clone)]
pub struct Integer(Number);

/// A number that fits into an `i64` is always a small one, so equal numbers look the same.
#[derive(Clone)]
enum Number {
    Small(i64),
    /// Twice the number of digits in use, plus one for a negative number. Then the digits, lowest first,
    /// the last of which is not zero. There may be unused room after them.
    Large(Box<[u64]>),
}

// An empty pointer marks the small ones. On 32-bit x86 that takes 12 bytes.
const _: () = assert!(size_of::<Integer>() <= 16);

/// Memory for a large number with this many digits.
fn block(digits: usize) -> Box<[u64]> {
    vec![0; digits + 1].into_boxed_slice()
}

impl Integer {
    /// The number 0.
    pub const ZERO: Integer = Integer(Small(0));
    /// The number 1.
    pub const ONE: Integer = Integer(Small(1));

    /// The sign and the digits, without zeros at the top. `word` lends its place to a small number.
    #[inline(always)]
    fn view<'a>(&'a self, word: &'a mut u64) -> (bool, &'a [u64]) {
        match &self.0 {
            Small(small) => {
                *word = small.unsigned_abs();
                (*small < 0, &std::slice::from_ref(word)[..usize::from(*small != 0)])
            }
            Large(words) => (words[0] & 1 == 1, &words[1..=(words[0] >> 1) as usize]),
        }
    }

    /// Calls the function with whether the number is negative, and with its digits of 64 bits, lowest
    /// first and without zeros at the top.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// let x = Integer::from(-5);
    /// assert!(x.with_digits(|is_negative, digits| is_negative && digits == [5]));
    /// ```
    #[inline]
    pub fn with_digits<T>(&self, use_them: impl FnOnce(bool, &[u64]) -> T) -> T {
        let mut word = 0;
        let (is_negative, digits) = self.view(&mut word);
        use_them(is_negative, digits)
    }

    /// The number with this sign and these digits of 64 bits, lowest first.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from_digits(true, &[7, 0]), Integer::from(-7));
    /// ```
    #[must_use]
    pub fn from_digits(is_negative: bool, digits: &[u64]) -> Integer {
        let digits = trim(digits);
        if let Some(small) = small_from(is_negative, digits) {
            return Integer(Small(small));
        }
        let mut words = block(digits.len());
        words[1..].copy_from_slice(digits);
        Integer::from_block(is_negative, words, digits.len())
    }

    /// Makes a number of a block whose digits are in place. Only so many of them count.
    #[inline]
    fn from_block(is_negative: bool, mut words: Box<[u64]>, digits: usize) -> Integer {
        let digits = trim(&words[1..=digits]).len();
        if let Some(small) = small_from(is_negative, &words[1..=digits]) {
            return Integer(Small(small));
        }
        if words.len() > 2 * digits + 8 {
            words = words[..=digits].into();
        }
        words[0] = (digits as u64) << 1 | u64::from(is_negative);
        Integer(Large(words))
    }

    /// The old block if it has room for this many digits, or a new one. The number is 0 afterwards.
    #[inline]
    fn take_block(&mut self, digits: usize) -> Box<[u64]> {
        match std::mem::replace(&mut self.0, Small(0)) {
            Large(words) if words.len() > digits => words,
            _ => block(digits),
        }
    }

    /// Whether this is 0.
    #[must_use]
    #[inline]
    pub fn is_zero(&self) -> bool {
        matches!(self.0, Small(0))
    }

    /// Whether this is 1.
    #[must_use]
    #[inline]
    pub fn is_one(&self) -> bool {
        matches!(self.0, Small(1))
    }

    /// Whether this is below 0.
    #[must_use]
    #[inline]
    pub fn is_negative(&self) -> bool {
        match &self.0 {
            Small(small) => *small < 0,
            Large(words) => words[0] & 1 == 1,
        }
    }

    /// Whether this can be divided by 2.
    #[must_use]
    #[inline]
    pub fn is_even(&self) -> bool {
        match &self.0 {
            Small(small) => small & 1 == 0,
            Large(words) => words[1] & 1 == 0,
        }
    }

    /// The number without its sign.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(-3).abs(), Integer::from(3));
    /// ```
    #[must_use]
    pub fn abs(&self) -> Integer {
        if self.is_negative() { -self } else { self.clone() }
    }

    /// How many bits the number has without its sign. Zero has none.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(8).bits(), 4);
    /// assert_eq!(Integer::from(0).bits(), 0);
    /// ```
    #[must_use]
    #[inline]
    pub fn bits(&self) -> usize {
        self.with_digits(|_, digits| digits::bits(digits))
    }

    /// The bit at a place of the number without its sign. The lowest one has the place 0.
    #[must_use]
    pub fn bit(&self, place: usize) -> bool {
        self.with_digits(|_, digits| {
            digits.get(place / 64).is_some_and(|digit| digit >> (place % 64) & 1 == 1)
        })
    }

    /// How often the number can be divided by 2. Zero counts as 0 here.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert_eq!(Integer::from(-24).trailing_zeros(), 3);
    /// ```
    #[must_use]
    pub fn trailing_zeros(&self) -> usize {
        self.with_digits(|_, digits| {
            let zeros = digits.iter().take_while(|&&digit| digit == 0).count();
            digits.get(zeros).map_or(0, |digit| 64 * zeros + digit.trailing_zeros() as usize)
        })
    }

    /// Compares two numbers without their signs.
    ///
    /// ```
    /// use sorrel_int::Integer;
    /// assert!(Integer::from(-7).compare_sizes(&Integer::from(5)).is_gt());
    /// ```
    #[must_use]
    pub fn compare_sizes(&self, other: &Integer) -> Ordering {
        self.with_digits(|_, a| other.with_digits(|_, b| compare(a, b)))
    }
}

/// The number as an `i64`, if it is one.
#[inline]
fn small_from(is_negative: bool, digits: &[u64]) -> Option<i64> {
    match (digits, is_negative) {
        ([], _) => Some(0),
        (&[digit], false) => i64::try_from(digit).ok(),
        (&[digit], true) => 0i64.checked_sub_unsigned(digit),
        _ => None,
    }
}

impl Default for Integer {
    fn default() -> Integer {
        Integer::ZERO
    }
}

impl PartialEq for Integer {
    #[inline]
    fn eq(&self, other: &Integer) -> bool {
        match (&self.0, &other.0) {
            (Small(a), Small(b)) => a == b,
            (Large(a), Large(b)) => {
                let used = (a[0] >> 1) as usize;
                a[0] == b[0] && a[1..=used] == b[1..=used]
            }
            _ => false,
        }
    }
}

impl Eq for Integer {}

impl PartialEq<i64> for Integer {
    fn eq(&self, other: &i64) -> bool {
        matches!(&self.0, Small(small) if small == other)
    }
}

impl Hash for Integer {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match &self.0 {
            Small(small) => small.hash(state),
            Large(words) => words[..=(words[0] >> 1) as usize].hash(state),
        }
    }
}

impl Ord for Integer {
    fn cmp(&self, other: &Integer) -> Ordering {
        if let (Small(a), Small(b)) = (&self.0, &other.0) {
            return a.cmp(b);
        }
        match (self.is_negative(), other.is_negative()) {
            (false, false) => self.compare_sizes(other),
            (true, true) => other.compare_sizes(self),
            (false, true) => Ordering::Greater,
            (true, false) => Ordering::Less,
        }
    }
}

impl PartialOrd for Integer {
    fn partial_cmp(&self, other: &Integer) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialOrd<i64> for Integer {
    fn partial_cmp(&self, other: &i64) -> Option<Ordering> {
        Some(self.cmp(&Integer::from(*other)))
    }
}
