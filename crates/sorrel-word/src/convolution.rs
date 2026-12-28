//! Products of long lists through the transform: modulo a few primes first, and then the true numbers
//! from their remainders.

use crate::Modulus;
use crate::transform::{Arithmetic, Fastest, Table, length};
use sorrel_base::{Limits, Result};

/// A list of coefficients whose remainders modulo a prime can be taken.
trait Factor<A: Arithmetic> {
    fn count(&self) -> usize;
    fn load(&self, table: &Table<A>, out: &mut [A::Value]);
}

/// Coefficients of one word.
struct Words<'a>(&'a [u64]);

impl<A: Arithmetic> Factor<A> for Words<'_> {
    fn count(&self) -> usize {
        self.0.len()
    }

    fn load(&self, table: &Table<A>, out: &mut [A::Value]) {
        for (out, &word) in out.iter_mut().zip(self.0) {
            *out = table.arithmetic.load(word);
        }
    }
}

/// A large number, cut into coefficients of so many bits.
struct Cuts<'a> {
    digits: &'a [u64],
    width: usize,
}

impl<A: Arithmetic> Factor<A> for Cuts<'_> {
    fn count(&self) -> usize {
        (64 * self.digits.len()).div_ceil(self.width)
    }

    fn load(&self, table: &Table<A>, out: &mut [A::Value]) {
        let digit = |i: usize| u128::from(self.digits.get(i).copied().unwrap_or(0));
        let mask = u64::MAX >> (64 - self.width);
        for (i, out) in out.iter_mut().enumerate() {
            let place = i * self.width;
            let two = digit(place / 64) | digit(place / 64 + 1) << 64;
            *out = table.arithmetic.load((two >> (place % 64)) as u64 & mask);
        }
    }
}

/// An integer that can show its sign and its digits of 64 bits, lowest first.
pub trait Digits {
    /// Calls the function with whether the number is negative, and with its digits.
    fn with_digits<T>(&self, use_them: impl FnOnce(bool, &[u64]) -> T) -> T;
}

struct Integers<'a, T>(&'a [T]);

impl<A: Arithmetic, T: Digits> Factor<A> for Integers<'_, T> {
    fn count(&self) -> usize {
        self.0.len()
    }

    fn load(&self, table: &Table<A>, out: &mut [A::Value]) {
        let f = table.arithmetic;
        let step = f.root(table.prime.reduce_wide(1 << 64));
        let next = |high, &digit: &u64| f.reduce(f.add(f.mul(high, step), f.load(digit)));
        for (out, number) in out.iter_mut().zip(self.0) {
            *out = number.with_digits(|is_negative, digits| {
                let size = digits.iter().rev().fold(A::Value::default(), next);
                if is_negative { f.sub(A::Value::default(), size) } else { size }
            });
        }
    }
}

/// Products of two polynomials modulo several primes.
struct Engine<A: Arithmetic> {
    tables: Vec<Table<A>>,
    points: usize,
}

/// How large numbers can be so that these many primes tell them apart, in bits. Two bits are left over
/// for `Joiner`.
fn capacity<A: Arithmetic>(primes: usize) -> usize {
    (A::BITS * primes as f64) as usize - 2
}

/// How many places are turned into words at once.
const BLOCK: usize = 64;

impl<A: Arithmetic> Engine<A> {
    fn new(coefficients: usize, primes: usize) -> Engine<A> {
        let points = length(coefficients);
        let tables = A::PRIMES[..primes].iter().map(|&p| Table::new(p, points)).collect();
        Engine { tables, points }
    }

    /// The bytes for the lists of values, which are by far the largest part. A program with addresses of
    /// 32 bits can hold factors for which these are too many to be counted.
    fn bytes(coefficients: usize, primes: usize) -> usize {
        length(coefficients).saturating_mul((primes + 2) * size_of::<A::Value>())
    }

    fn values(
        &self,
        table: &Table<A>,
        a: &impl Factor<A>,
        limits: &Limits,
    ) -> Result<Vec<A::Value>> {
        let mut x = vec![A::Value::default(); self.points];
        a.load(table, &mut x[..a.count()]);
        table.forward(&mut x, a.count(), limits)?;
        Ok(x)
    }

    /// The remainders of the product modulo each prime, times the factor that `Joiner` wants. There is
    /// no second factor when a number is squared.
    fn product<F: Factor<A>>(
        &self,
        a: &F,
        b: Option<F>,
        limits: &Limits,
    ) -> Result<Vec<Vec<A::Value>>> {
        let mut results = Vec::with_capacity(self.tables.len());
        for (i, table) in self.tables.iter().enumerate() {
            let mut x = self.values(table, a, limits)?;
            let y = b.as_ref().map(|b| self.values(table, b, limits)).transpose()?;
            multiply_values(table, &mut x, y.as_deref(), self.share(i)?);
            table.backward(&mut x, limits)?;
            results.push(x);
        }
        Ok(results)
    }

    /// The inverse of the product of all other primes.
    fn share(&self, i: usize) -> Result<u64> {
        let p = self.tables[i].prime;
        let others =
            self.tables.iter().map(|table| table.prime.value()).filter(|&q| q != p.value());
        p.inverse(others.fold(1, |all, q| p.mul(all, p.reduce(q))))
    }

    /// The remainders of some neighbours as words, one row for each prime.
    fn words(&self, lists: &[Vec<A::Value>], start: usize) -> [[u64; BLOCK]; 8] {
        let mut words = [[0; BLOCK]; 8];
        for ((row, list), table) in words.iter_mut().zip(lists).zip(&self.tables) {
            for (word, &x) in row.iter_mut().zip(&list[start..]) {
                *word = table.arithmetic.store(x);
            }
        }
        words
    }
}

/// The product at each point, times what undoes the transform.
fn multiply_values<A: Arithmetic>(
    table: &Table<A>,
    x: &mut [A::Value],
    y: Option<&[A::Value]>,
    share: u64,
) {
    let f = table.arithmetic;
    let mut place = 0;
    for (count, scale) in table.scales(x.len()) {
        let scale = f.root(table.prime.mul(scale, share));
        let part = &mut x[place..place + count];
        match y {
            Some(y) => part
                .iter_mut()
                .zip(&y[place..])
                .for_each(|(x, &y)| *x = f.product(f.mul(*x, scale), y)),
            None => part.iter_mut().for_each(|x| *x = f.product(f.mul(*x, scale), *x)),
        }
        place += count;
    }
}

/// Finds a number x from its remainders modulo the primes p.
///
/// Let P be the product of all primes, and let t be x / (P / p) modulo p. Then x is the sum of all
/// t * (P / p), minus a multiple of P. The sum of all t / p says which multiple: it is x / P plus a whole
/// number, and x / P is known to be small.
struct Joiner<const WORDS: usize> {
    /// The products of all other primes, for each prime.
    others: Vec<[u64; WORDS]>,
    reciprocals: Vec<f64>,
    /// 0, 1, 2, ... times the product of all primes.
    multiples: Vec<[u64; WORDS]>,
}

fn product_of<const WORDS: usize>(numbers: impl Iterator<Item = u64>) -> [u64; WORDS] {
    let mut all = [0; WORDS];
    all[0] = 1;
    for number in numbers {
        let mut carry = 0;
        for digit in &mut all {
            (*digit, carry) = u64::carrying_mul(*digit, number, carry);
        }
    }
    all
}

/// Rounding errors are far below this, and the numbers are at most a quarter of the way to 1.
const TINY: f64 = 1e-6;

impl<const WORDS: usize> Joiner<WORDS> {
    fn new(primes: &[u64]) -> Joiner<WORDS> {
        let others = |p: &u64| product_of(primes.iter().copied().filter(|q| q != p));
        let all = product_of(primes.iter().copied());
        let mut multiples = vec![[0; WORDS]];
        for i in 0..primes.len() {
            let mut next = multiples[i];
            add(&mut next, &all);
            multiples.push(next);
        }
        Joiner {
            others: primes.iter().map(others).collect(),
            reciprocals: primes.iter().map(|&p| 1.0 / p as f64).collect(),
            multiples,
        }
    }

    /// The number itself, from -P / 4 to P / 4 for a `shift` of 1/2, or from 0 to P / 4 for a tiny one.
    /// A negative one comes as its two's complement. Its remainders are at one place of all rows.
    #[inline(always)]
    fn join(&self, words: &[[u64; BLOCK]; 8], place: usize, shift: f64) -> [u64; WORDS] {
        let mut sum = [0u64; WORDS];
        let mut wraps = shift;
        for ((row, other), reciprocal) in words.iter().zip(&self.others).zip(&self.reciprocals) {
            let t = row[place % BLOCK];
            wraps += t as f64 * reciprocal;
            let mut carry = 0;
            for (sum, &digit) in sum.iter_mut().zip(other) {
                (*sum, carry) = digit.carrying_mul_add(t, *sum, carry);
            }
        }
        subtract(&mut sum, &self.multiples[wraps as usize]);
        sum
    }
}

#[inline(always)]
fn add<const WORDS: usize>(sum: &mut [u64; WORDS], b: &[u64; WORDS]) {
    let mut carry = false;
    for (sum, &b) in sum.iter_mut().zip(b) {
        (*sum, carry) = sum.carrying_add(b, carry);
    }
}

#[inline(always)]
fn subtract<const WORDS: usize>(sum: &mut [u64; WORDS], b: &[u64; WORDS]) {
    let mut borrow = false;
    for (sum, &b) in sum.iter_mut().zip(b) {
        (*sum, borrow) = sum.borrowing_sub(b, borrow);
    }
}

fn bits(n: usize) -> usize {
    (usize::BITS - n.leading_zeros()) as usize
}

/// How many primes tell apart numbers of so many bits, if there are enough.
fn primes_for<A: Arithmetic>(bits: usize) -> Option<usize> {
    (1..=A::PRIMES.len()).find(|&k| capacity::<A>(k) >= bits)
}

/// The product of two polynomials modulo `n`, given by their coefficients, lowest first.
///
/// ```
/// use sorrel_word::{Modulus, multiply_mod};
/// use sorrel_base::Limits;
/// let n = Modulus::new(10).unwrap();
/// // (1 + 2 * x) * (3 + 4 * x) = 3 + 10 * x + 8 * x^2
/// assert_eq!(multiply_mod(&[1, 2], &[3, 4], &n, &Limits::none()).unwrap(), [3, 0, 8]);
/// ```
pub fn multiply_mod(a: &[u64], b: &[u64], n: &Modulus, limits: &Limits) -> Result<Vec<u64>> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    multiply_mod_with::<Fastest>(a, b, n, limits)
}

/// A `Joiner` whose numbers are reduced modulo `n` from the start.
struct JoinerMod {
    n: Modulus,
    others: Vec<u64>,
    reciprocals: Vec<f64>,
    multiples: Vec<u64>,
}

impl JoinerMod {
    fn new(primes: &[u64], n: &Modulus) -> JoinerMod {
        let joiner = Joiner::<8>::new(primes);
        let reduce = |x: &[u64; 8]| x.iter().rev().fold(0, |high, &x| n.div_rem_wide(high, x).1);
        JoinerMod {
            n: *n,
            others: joiner.others.iter().map(reduce).collect(),
            reciprocals: joiner.reciprocals,
            multiples: joiner.multiples.iter().map(|x| n.negate(reduce(x))).collect(),
        }
    }

    #[inline(always)]
    fn join(&self, words: &[[u64; BLOCK]; 8], place: usize) -> u64 {
        let (mut sum, mut wraps) = (0u128, TINY);
        for ((row, &other), reciprocal) in words.iter().zip(&self.others).zip(&self.reciprocals) {
            let t = row[place % BLOCK];
            sum += u128::from(t) * u128::from(other);
            wraps += t as f64 * reciprocal;
        }
        self.n.reduce_wide(sum + u128::from(self.multiples[wraps as usize]))
    }
}

fn multiply_mod_with<A: Arithmetic>(
    a: &[u64],
    b: &[u64],
    n: &Modulus,
    limits: &Limits,
) -> Result<Vec<u64>> {
    let count = a.len() + b.len() - 1;
    // At most 2 * 64 + 64 bits, for which four primes are enough.
    let primes = primes_for::<A>(2 * n.bits() as usize + bits(a.len().min(b.len()))).unwrap_or(8);
    let _room = limits.room(Engine::<A>::bytes(count, primes))?;
    let engine = Engine::<A>::new(count, primes);
    let second = (!std::ptr::eq(a, b)).then_some(Words(b));
    let lists = engine.product(&Words(a), second, limits)?;
    let joiner = JoinerMod::new(&A::PRIMES[..primes], n);
    let mut result = Vec::with_capacity(count);
    for start in (0..count).step_by(BLOCK) {
        let words = engine.words(&lists, start);
        result.extend((start..count.min(start + BLOCK)).map(|place| joiner.join(&words, place)));
    }
    Ok(result)
}

/// The product of two large numbers, given by their digits of 64 bits, lowest first. `out` has room for
/// the digits of both.
///
/// ```
/// use sorrel_base::Limits;
/// let mut out = [0; 3];
/// sorrel_word::multiply_digits(&mut out, &[u64::MAX, 1], &[2], &Limits::none()).unwrap();
/// assert_eq!(out, [u64::MAX - 1, 3, 0]);
/// ```
pub fn multiply_digits(out: &mut [u64], a: &[u64], b: &[u64], limits: &Limits) -> Result<()> {
    multiply_digits_with::<Fastest>(out, a, b, limits)
}

/// The best way to cut a product of so many digits: a number of primes, and the bits of a coefficient,
/// at most 64. The fewest points for all primes together win.
fn best_cut<A: Arithmetic>(digits: usize) -> (usize, usize) {
    // The number of points depends on the width, but its logarithm hardly does.
    let count = bits(2 * digits + 16) + 1;
    let cut = |primes| (primes, ((capacity::<A>(primes) - count) / 2).min(64));
    let cost = |&(primes, width): &(usize, usize)| primes * length((64 * digits).div_ceil(width));
    [cut(2), cut(3)].into_iter().min_by_key(cost).unwrap_or(cut(3))
}

fn multiply_digits_with<A: Arithmetic>(
    out: &mut [u64],
    a: &[u64],
    b: &[u64],
    limits: &Limits,
) -> Result<()> {
    let (primes, width) = best_cut::<A>(a.len() + b.len());
    let count = (64 * (a.len() + b.len())).div_ceil(width);
    let _room = limits.room(Engine::<A>::bytes(count, primes))?;
    let engine = Engine::<A>::new(count, primes);
    let second = (!std::ptr::eq(a, b)).then_some(Cuts { digits: b, width });
    let lists = engine.product(&Cuts { digits: a, width }, second, limits)?;
    out.fill(0);
    add_up(out, &engine, &lists, (count, width));
    Ok(())
}

/// Adds the coefficients up at their places. What doesn't fit into one place goes on to the next.
fn add_up<A: Arithmetic>(
    out: &mut [u64],
    engine: &Engine<A>,
    lists: &[Vec<A::Value>],
    (count, width): (usize, usize),
) {
    let joiner = Joiner::<3>::new(&A::PRIMES[..lists.len()]);
    let mut carry = [0u64; 3];
    for start in (0..count).step_by(BLOCK) {
        let words = engine.words(lists, start);
        for place in start..count.min(start + BLOCK) {
            add(&mut carry, &joiner.join(&words, place, TINY));
            put(out, place * width, width, &mut carry);
        }
    }
}

/// Moves the lowest bits of a number to their place in `out`, where there are zeros so far.
#[inline(always)]
fn put(out: &mut [u64], place: usize, width: usize, number: &mut [u64; 3]) {
    let part = u128::from(number[0] & u64::MAX >> (64 - width)) << (place % 64);
    if let Some(out) = out.get_mut(place / 64) {
        *out |= part as u64;
    }
    if let Some(out) = out.get_mut(place / 64 + 1) {
        *out |= (part >> 64) as u64;
    }
    let [a, b, c] = *number;
    let up = 64 - width;
    *number = match width {
        64 => [b, c, 0],
        _ => [a >> width | b << up, b >> width | c << up, c >> width],
    };
}

/// The product of two polynomials with integer coefficients of up to so many bits. Each coefficient of the
/// product goes to `each`: whether it is negative, and its digits, which may end in zeros.
///
/// It returns `false`, and does nothing, if the numbers are too large for this method.
pub fn multiply_integers<T: Digits>(
    a: (&[T], usize),
    b: (&[T], usize),
    limits: &Limits,
    each: impl FnMut(bool, &[u64]),
) -> Result<bool> {
    multiply_integers_with::<Fastest, T>(a, b, limits, each)
}

fn multiply_integers_with<A: Arithmetic, T: Digits>(
    (a, a_bits): (&[T], usize),
    (b, b_bits): (&[T], usize),
    limits: &Limits,
    each: impl FnMut(bool, &[u64]),
) -> Result<bool> {
    // One more bit for the sign.
    let needed = a_bits + b_bits + bits(a.len().min(b.len())) + 1;
    let Some(primes) = primes_for::<A>(needed) else { return Ok(false) };
    if a.is_empty() || b.is_empty() {
        return Ok(true);
    }
    let count = a.len() + b.len() - 1;
    let _room = limits.room(Engine::<A>::bytes(count, primes))?;
    let engine = Engine::<A>::new(count, primes);
    let second = (!std::ptr::eq(a, b)).then_some(Integers(b));
    let lists = engine.product(&Integers(a), second, limits)?;
    match (A::BITS * primes as f64) as usize / 64 + 1 {
        1 | 2 => hand_out::<A, 2>(&engine, &lists, count, each),
        3 | 4 => hand_out::<A, 4>(&engine, &lists, count, each),
        _ => hand_out::<A, 8>(&engine, &lists, count, each),
    }
    Ok(true)
}

fn hand_out<A: Arithmetic, const WORDS: usize>(
    engine: &Engine<A>,
    lists: &[Vec<A::Value>],
    count: usize,
    mut each: impl FnMut(bool, &[u64]),
) {
    let joiner = Joiner::<WORDS>::new(&A::PRIMES[..lists.len()]);
    for start in (0..count).step_by(BLOCK) {
        let words = engine.words(lists, start);
        for place in start..count.min(start + BLOCK) {
            let (is_negative, size) = signed(joiner.join(&words, place, 0.5));
            each(is_negative, &size);
        }
    }
}

/// The sign and the size of a number that is given as its two's complement.
fn signed<const WORDS: usize>(number: [u64; WORDS]) -> (bool, [u64; WORDS]) {
    if number[WORDS - 1] >> 63 == 0 {
        return (false, number);
    }
    let mut size = [0; WORDS];
    subtract(&mut size, &number);
    (true, size)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::{MODULI, residues};
    use crate::transform::{Float, Whole};
    use sorrel_base::Random;

    fn check_mod<A: Arithmetic>(random: &mut Random, m: &Modulus, (la, lb): (usize, usize)) {
        let n = m.value();
        let (a, b) = (residues(random, la, n, lb % 2 == 0), residues(random, lb, n, la > 100));
        let mut slow = vec![0; la + lb - 1];
        for (i, &x) in a.iter().enumerate() {
            m.add_multiple(&mut slow[i..i + lb], x, &b);
        }
        let multiply =
            |a: &[u64], b: &[u64]| multiply_mod_with::<A>(a, b, m, &Limits::none()).unwrap();
        assert_eq!(multiply(&a, &b), slow, "{la} by {lb} modulo {n}");
        assert_eq!(multiply(&a, &a), multiply(&a, &a.clone()), "square of {la} modulo {n}");
    }

    #[test]
    fn products_mod_n() {
        let mut random = Random::new(7);
        for m in MODULI.map(|n| Modulus::new(n).unwrap()) {
            for lengths in [(1, 1), (5, 3), (40, 41), (70, 12), (200, 151)] {
                check_mod::<Float>(&mut random, &m, lengths);
                check_mod::<Whole>(&mut random, &m, lengths);
            }
        }
    }

    #[test]
    fn the_room_for_a_product_never_wraps_around() {
        assert_eq!(Engine::<Whole>::bytes(usize::MAX / 8, 3), usize::MAX);
    }

    fn schoolbook(a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut out = vec![0u64; a.len() + b.len()];
        for (i, &x) in a.iter().enumerate() {
            let mut carry = 0;
            for (out, &y) in out[i..].iter_mut().zip(b) {
                (*out, carry) = x.carrying_mul_add(y, *out, carry);
            }
            out[i + b.len()] = carry;
        }
        out
    }

    fn check_digits<A: Arithmetic>(a: &[u64], b: &[u64]) {
        let mut out = vec![7; a.len() + b.len()];
        multiply_digits_with::<A>(&mut out, a, b, &Limits::none()).unwrap();
        assert_eq!(out, schoolbook(a, b), "{} by {} digits", a.len(), b.len());
        let mut square = vec![7; 2 * a.len()];
        multiply_digits_with::<A>(&mut square, a, a, &Limits::none()).unwrap();
        assert_eq!(square, schoolbook(a, a), "square of {} digits", a.len());
    }

    #[test]
    fn products_of_digits() {
        let mut random = Random::new(8);
        for (la, lb) in [(1, 1), (2, 1), (7, 9), (40, 41), (100, 3), (300, 299), (1000, 777)] {
            for kind in 0..3 {
                let (a, b) = (random.digits(la, kind), random.digits(lb, kind));
                check_digits::<Float>(&a, &b);
                check_digits::<Whole>(&a, &b);
            }
        }
    }

    #[derive(Clone, PartialEq, Debug)]
    struct Signed(bool, Vec<u64>);

    impl Digits for Signed {
        fn with_digits<T>(&self, use_them: impl FnOnce(bool, &[u64]) -> T) -> T {
            use_them(self.0, &self.1)
        }
    }

    impl Signed {
        fn list(random: &mut Random, count: usize, words: usize, kind: usize) -> Vec<Signed> {
            let mut number =
                || Signed(random.below(2) == 0 && kind < 2, random.digits(words, kind));
            (0..count).map(|_| number()).collect()
        }

        /// This number modulo 2^640, so that adding up needs no signs.
        fn wrapped(&self) -> [u64; 10] {
            let mut size = [0; 10];
            size[..self.1.len()].copy_from_slice(&self.1);
            let mut result = [0; 10];
            if self.0 {
                subtract(&mut result, &size)
            } else {
                result = size
            }
            result
        }
    }

    fn check_integers<A: Arithmetic>(a: &[Signed], b: &[Signed], size: usize) {
        let mut results = Vec::new();
        let collect = |is_negative, digits: &[u64]| {
            results.push(Signed(is_negative, digits.to_vec()).wrapped());
        };
        let none = Limits::none();
        let done = multiply_integers_with::<A, _>((a, size), (b, size), &none, collect);
        assert_eq!(done, Ok(true));
        let mut slow = vec![[0; 10]; a.len() + b.len() - 1];
        for (i, a) in a.iter().enumerate() {
            for (sum, b) in slow[i..].iter_mut().zip(b) {
                add(sum, &Signed(a.0 != b.0, schoolbook(&a.1, &b.1)).wrapped());
            }
        }
        assert_eq!(results, slow, "{size} bits");
    }

    #[test]
    fn products_of_integer_polynomials() {
        let mut random = Random::new(9);
        for (words, la, lb) in [(1, 4, 3), (1, 90, 60), (2, 33, 70), (3, 30, 20)] {
            for kind in 0..3 {
                let a = Signed::list(&mut random, la, words, kind);
                let b = Signed::list(&mut random, lb, words, kind);
                check_integers::<Float>(&a, &b, 64 * words);
                check_integers::<Whole>(&a, &b, 64 * words);
            }
        }
        let long = [Signed(false, vec![1; 9])];
        let none = |_: bool, _: &[u64]| unreachable!();
        let long = (&long[..], 576);
        assert_eq!(multiply_integers(long, long, &Limits::none(), none), Ok(false));
    }

    /// For every size, only the largest numbers show whether there are enough primes. Eight of them are
    /// enough for 190 bits.
    #[test]
    fn the_largest_integers_of_every_size() {
        for bits in 1..=190 {
            let mut digits = vec![u64::MAX; usize::div_ceil(bits, 64)];
            digits[(bits - 1) / 64] >>= (64 - bits % 64) % 64;
            let list = |is_negative, count| vec![Signed(is_negative, digits.clone()); count];
            for is_negative in [false, true] {
                check_integers::<Float>(&list(is_negative, 17), &list(false, 30), bits);
                check_integers::<Whole>(&list(is_negative, 17), &list(false, 30), bits);
            }
        }
    }

    #[test]
    fn memory_is_limited() {
        let a = vec![1; 1 << 14];
        let mut out = vec![0; 1 << 15];
        let limits = Limits::none().with_bytes(100_000);
        assert!(multiply_digits(&mut out, &a, &a, &limits).is_err());
        assert!(multiply_mod(&a, &a, &Modulus::new(7).unwrap(), &limits).is_err());
    }
}
