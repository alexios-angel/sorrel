//! Products of polynomials, range by range.
//!
//! Each monomial is a number here, its key, and a product of monomials is the sum of their keys. The keys of
//! the product are cut into ranges, and all products of two terms that fall into the highest range are added
//! up first, then those of the next one, so that the sums that are worked on stay in the processor's cache.
//! A row, which is one term times all of the other factor, is sorted, so it goes through the ranges once.
//! Gastineau and Laskar, "Highly scalable multiplication for distributed sparse multivariate polynomials on
//! many-core systems", 2013, cut the product like this to share it among many processors.

use crate::sums::Sums;
use sorrel_base::{Limits, Result};
use std::cmp::Reverse;
use std::fmt::Debug;
use std::ops::Add;

/// A monomial as a number: the higher monomial is the larger number, and products are sums.
pub trait Key: Copy + Ord + Add<Output = Self> + Debug + Send + Sync + 'static {
    /// The key of the monomial 1.
    const ONE: Self;
    /// A number that is no key.
    const NONE: Self;
    /// The key with this value.
    fn from_wide(value: u128) -> Self;
    /// The value of the key.
    fn to_wide(self) -> u128;
    /// A number that looks random, in its high bits.
    fn mixed(self) -> u64;
}

/// An odd number near 2^64 divided by the golden ratio, which spreads numbers evenly that have equal
/// distances (Knuth, "The Art of Computer Programming", volume 3, "Hashing").
const GOLDEN: u64 = 0x9e37_79b9_7f4a_7c15;

impl Key for u64 {
    const ONE: u64 = 0;
    const NONE: u64 = u64::MAX;

    #[inline]
    fn from_wide(value: u128) -> u64 {
        value as u64
    }
    #[inline]
    fn to_wide(self) -> u128 {
        self.into()
    }
    #[inline]
    fn mixed(self) -> u64 {
        self.wrapping_mul(GOLDEN)
    }
}

impl Key for u128 {
    const ONE: u128 = 0;
    const NONE: u128 = u128::MAX;

    #[inline]
    fn from_wide(value: u128) -> u128 {
        value
    }
    #[inline]
    fn to_wide(self) -> u128 {
        self
    }
    #[inline]
    fn mixed(self) -> u64 {
        let high = ((self >> 64) as u64).wrapping_mul(GOLDEN);
        (self as u64 ^ high ^ high >> 32).wrapping_mul(GOLDEN)
    }
}

/// The terms of a polynomial from the highest one down: their keys and their coefficients.
#[derive(Debug)]
pub struct Terms<'a, K, N> {
    pub(crate) keys: &'a [K],
    pub(crate) numbers: &'a [N],
}

impl<'a, K, N> Terms<'a, K, N> {
    /// The same keys with other coefficients.
    pub(crate) fn with<M>(&self, numbers: &'a [M]) -> Terms<'a, K, M> {
        Terms { keys: self.keys, numbers }
    }

    /// Whether there are more products for each cell than so many.
    pub(crate) fn is_dense(
        &self,
        other: &Terms<K, N>,
        cells: Option<usize>,
        enough: impl Fn(usize) -> usize,
    ) -> bool {
        let products = self.numbers.len().saturating_mul(other.numbers.len());
        cells.is_some_and(|cells| products / cells > enough(cells))
    }
}

/// Copying is always possible, because the lists are only borrowed.
impl<K, N> Clone for Terms<'_, K, N> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<K, N> Copy for Terms<'_, K, N> {}

/// The keys and the coefficients of a product, from the highest term down and without zeros.
pub type Product<K, E> = (Vec<K>, Vec<E>);

/// The sums that belong to one range of keys.
pub(crate) trait Table<K, S: Sums> {
    /// Gets ready for keys from this one on.
    fn start(&mut self, low: K);
    /// Adds the product of two coefficients to the sum with this key.
    fn add(&mut self, sums: &S, key: K, a: S::Number, b: S::Number) -> Result<()>;
    /// Moves the sums out, from the highest one down.
    fn empty_into(&mut self, sums: &S, out: &mut Product<K, S::Element>);
}

/// One sum for each key of the range.
pub(crate) struct Cells<T> {
    pub low: usize,
    pub cells: Vec<T>,
}

impl<K: Key, S: Sums> Table<K, S> for Cells<S::Sum> {
    fn start(&mut self, low: K) {
        self.low = low.to_wide() as usize;
    }
    #[inline]
    fn add(&mut self, sums: &S, key: K, a: S::Number, b: S::Number) -> Result<()> {
        sums.add(&mut self.cells[key.to_wide() as usize - self.low], a, b)
    }
    fn empty_into(&mut self, sums: &S, out: &mut Product<K, S::Element>) {
        for (place, cell) in self.cells.iter_mut().enumerate().rev() {
            if let Some(number) = sums.finish(std::mem::replace(cell, sums.zero())) {
                out.0.push(K::from_wide((self.low + place) as u128));
                out.1.push(number);
            }
        }
    }
}

/// A hash table with the sums whose keys occur. A sum is in the first free place after the one that its key
/// asks for.
struct Hashed<K, T> {
    /// At most half of them are taken. Their number is a power of two.
    places: Vec<(K, T)>,
    /// How far a mixed key is shifted to become a place.
    shift: u32,
    /// The keys that occur, and where they are.
    taken: Vec<(K, usize)>,
}

impl<K: Key, T: Clone> Hashed<K, T> {
    /// A table for so many keys. It grows when there are more.
    fn new(count: usize, zero: &T) -> Hashed<K, T> {
        let size = (2 * count).next_power_of_two().max(8);
        let places = vec![(K::NONE, zero.clone()); size];
        Hashed { places, shift: 64 - size.trailing_zeros(), taken: Vec::with_capacity(count) }
    }

    /// The place of a key, or the free one where it would be.
    #[inline]
    fn find(&self, key: K) -> usize {
        let last = self.places.len() - 1;
        let mut place = (key.mixed() >> self.shift) as usize & last;
        while self.places[place].0 != key && self.places[place].0 != K::NONE {
            place = (place + 1) & last;
        }
        place
    }

    /// Gives a new key its place.
    #[cold]
    fn insert(&mut self, key: K, zero: &T) -> usize {
        if 2 * self.taken.len() >= self.places.len() {
            let mut larger = Hashed::new(self.places.len(), zero);
            for (key, from) in std::mem::take(&mut self.taken) {
                let to = larger.insert(key, zero);
                std::mem::swap(&mut larger.places[to], &mut self.places[from]);
            }
            *self = larger;
        }
        let place = self.find(key);
        self.places[place].0 = key;
        self.taken.push((key, place));
        place
    }
}

impl<K: Key, S: Sums> Table<K, S> for Hashed<K, S::Sum> {
    fn start(&mut self, _: K) {}
    #[inline]
    fn add(&mut self, sums: &S, key: K, a: S::Number, b: S::Number) -> Result<()> {
        let mut place = self.find(key);
        if self.places[place].0 != key {
            place = self.insert(key, &sums.zero());
        }
        sums.add(&mut self.places[place].1, a, b)
    }
    fn empty_into(&mut self, sums: &S, out: &mut Product<K, S::Element>) {
        self.taken.sort_unstable_by_key(|&(key, _)| Reverse(key));
        for (key, place) in self.taken.drain(..) {
            let (_, sum) = std::mem::replace(&mut self.places[place], (K::NONE, sums.zero()));
            if let Some(number) = sums.finish(sum) {
                out.0.push(key);
                out.1.push(number);
            }
        }
    }
}

/// How many cells a range has when they are all added up. They fit into the smallest first cache.
pub(crate) const CELLS: usize = 1 << 11;
/// How many products a range has when its sums are in a hash table.
const PRODUCTS: usize = 1 << 15;
/// A row should have about this many products in a range, or finding their start takes too long.
pub(crate) const PER_ROW: usize = 8;

/// The product of two polynomials, of which the first one should be the shorter one. When there is a number
/// of cells, all keys of the product are below it, and each key gets a cell.
pub(crate) fn multiply<K: Key, S: Sums>(
    sums: &S,
    a: Terms<K, S::Number>,
    b: Terms<K, S::Number>,
    cells: Option<usize>,
    limits: &Limits,
) -> Result<Product<K, S::Element>> {
    let (rows, columns) = (a.keys.len(), b.keys.len());
    if let Some(cells) = cells {
        let width = CELLS.max(PER_ROW * (cells / columns.max(1))).min(cells);
        let lows = (0..cells.div_ceil(width)).rev().map(|i| K::from_wide((i * width) as u128));
        let _room = limits.room(width.saturating_mul(size_of::<S::Sum>()))?;
        let mut table = Cells { low: 0, cells: vec![sums.zero(); width] };
        return by_ranges(sums, a, b, lows, &mut table, limits);
    }
    let products = rows.saturating_mul(columns);
    let count = (products / PRODUCTS).min(columns / PER_ROW).max(1);
    let mut table = Hashed::new((products / count).min(PRODUCTS / 4), &sums.zero());
    by_ranges(sums, a, b, cut(a.keys, b.keys, count).into_iter(), &mut table, limits)
}

/// The lower ends of so many ranges, from the highest one down, that get about the same number of products.
fn cut<K: Key>(a: &[K], b: &[K], count: usize) -> Vec<K> {
    // Some of the products tell where the others are.
    let wanted = 16 * count;
    let from_a = wanted.isqrt().min(a.len());
    let from_b = (wanted / from_a.max(1)).min(b.len());
    let step = |keys: &[K], count: usize| keys.len().div_ceil(count.max(1)).max(1);
    let (step_a, step_b) = (step(a, from_a), step(b, from_b));
    let some_of_b = || b.iter().step_by(step_b);
    let mut keys: Vec<K> =
        a.iter().step_by(step_a).flat_map(|&x| some_of_b().map(move |&y| x + y)).collect();
    keys.sort_unstable_by(|x, y| y.cmp(x));
    let mut lows: Vec<K> = (1..count).map(|i| keys[i * keys.len() / count]).collect();
    lows.push(K::ONE);
    lows.dedup();
    lows
}

/// Adds up the products of one range after the other.
fn by_ranges<K: Key, S: Sums>(
    sums: &S,
    a: Terms<K, S::Number>,
    b: Terms<K, S::Number>,
    lows: impl Iterator<Item = K>,
    table: &mut impl Table<K, S>,
    limits: &Limits,
) -> Result<Product<K, S::Element>> {
    // How many products of each row are done.
    let mut done = vec![0; a.keys.len()];
    let mut finished = 0;
    let mut out = (Vec::new(), Vec::new());
    let mut room = (0, limits.room(0)?);
    for low in lows {
        limits.check()?;
        table.start(low);
        let mut rows = a.keys.iter().zip(a.numbers).zip(&mut done).skip(finished);
        // The first product of a row is its highest one, and the rows after it are lower still.
        while let Some(((&key, &number), done)) = rows.next()
            && add_row(sums, (key, number), b, done, low, table)?
        {}
        finished += done[finished..].iter().take_while(|&&done| done == b.keys.len()).count();
        table.empty_into(sums, &mut out);
        let bytes = out.0.capacity() * size_of::<K>() + out.1.capacity() * size_of::<S::Element>();
        if bytes > room.0 {
            room = (bytes, limits.room(bytes)?);
        }
    }
    Ok(out)
}

/// Adds the products of one row that are in the range or were in an earlier one, and says whether there are any.
#[inline]
pub(crate) fn add_row<K: Key, S: Sums>(
    sums: &S,
    (key, number): (K, S::Number),
    b: Terms<K, S::Number>,
    done: &mut usize,
    low: K,
    table: &mut impl Table<K, S>,
) -> Result<bool> {
    let mut count = *done;
    for (&key_b, &number_b) in b.keys[count..].iter().zip(&b.numbers[count..]) {
        if key + key_b < low {
            break;
        }
        table.add(sums, key + key_b, number, number_b)?;
        count += 1;
    }
    *done = count;
    Ok(count > 0)
}
