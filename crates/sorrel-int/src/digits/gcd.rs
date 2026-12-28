//! The greatest common divisor, with cofactors if asked for.
//!
//! Euclid's algorithm needs many short divisions of long numbers. Lehmer's idea is to find several
//! quotients from the highest digits alone, and to apply all of them to the long numbers at once. For
//! very long numbers the same idea works on halves: the quotients for the upper half of the digits come
//! from a call for numbers of half the length.
//!
//! The form without any swaps, and the proof that no result is negative, are from Möller, "On
//! Schönhage's algorithm and subquadratic integer GCD computation", Mathematics of Computation 77 (2008).

use super::{
    add_to, bits, compare, divide, multiply, remainder_by_digit, shift_left, shift_right,
    subtract_from, trim_list,
};
use sorrel_base::{Limits, Result};
use sorrel_word::Modulus;
use std::cmp::Ordering;

/// From this many digits on, the quotients for the upper part come from a call of their own.
const HALVES: usize = 240;
/// The same inside of such a call, where the matrix has to be computed as well.
const HALVES_INSIDE: usize = 90;

/// The greatest common divisor of two words, by Stein's algorithm.
pub(crate) fn gcd_words(mut a: u64, mut b: u64) -> u64 {
    if a == 0 || b == 0 {
        return a | b;
    }
    let shift = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    b >>= b.trailing_zeros();
    while a != b {
        let difference = a.abs_diff(b);
        b = a.min(b);
        a = difference >> difference.trailing_zeros();
    }
    a << shift
}

/// Several steps of Euclid's algorithm at once: (a, b) becomes (m00 * a - m01 * b, m11 * b - m10 * a).
/// The determinant is 1, so the common divisors stay the same.
type Steps = [[u64; 2]; 2];

/// The same steps for (b, a).
fn exchanged([[a, b], [c, d]]: Steps) -> Steps {
    [[d, c], [b, a]]
}

/// floor(a / b) and the remainder, for a `b` of more than one digit. Small quotients are most common.
#[inline(always)]
fn divide_wide(a: u128, b: u128) -> (u64, u128) {
    let mut rest = a;
    for quotient in 0..4 {
        if rest < b {
            return (quotient, rest);
        }
        rest -= b;
    }
    if b >> 96 == 0 {
        return ((rest / b) as u64 + 4, rest % b);
    }
    // The guess is never too large. For a `b` from 2^96 on, it is at most 2 too small.
    let mut quotient = (rest >> 64) as u64 / ((b >> 64) as u64 + 1);
    rest -= u128::from(quotient) * b;
    for _ in 0..2 {
        if rest >= b {
            rest -= b;
            quotient += 1;
        }
    }
    debug_assert!(rest < b);
    (quotient + 4, rest)
}

/// The steps that the highest 128 bits of two numbers decide, for an `a` that is not smaller. Both
/// results are at least `floor` at the same place.
///
/// The condition is Jebelean's, "A double-digit Lehmer-Euclid algorithm", 1995: the bits below can change
/// each remainder by less than its cofactor.
fn find_steps(mut a: u128, mut b: u128, floor: u128) -> Option<Steps> {
    // The cofactors of a and of b, without their signs, which take turns.
    let (mut old, mut new) = ([1u64, 0], [0u64, 1]);
    let mut is_odd = false;
    while b >> 64 != 0 {
        let (quotient, rest) = divide_wide(a, b);
        let next = |i: usize| new[i].checked_mul(quotient)?.checked_add(old[i]);
        let (Some(x), Some(y)) = (next(0), next(1)) else { break };
        if rest < floor.saturating_add(u128::from(y))
            || b - rest < u128::from(y) + u128::from(new[1])
        {
            break;
        }
        (old, new) = (new, [x, y]);
        (a, b) = (b, rest);
        is_odd = !is_odd;
    }
    match is_odd {
        false if old[1] == 0 => None,
        false => Some([old, new]),
        true => Some([new, old]),
    }
}

/// a, b = p0 * a - p1 * b, q0 * b - q1 * a. Neither result may be negative.
fn subtract_products(a: &mut [u64], b: &mut [u64], p: [u64; 2], q: [u64; 2]) {
    let mut carry = [0u64; 4];
    let mut borrow = [false; 2];
    for (a, b) in a.iter_mut().zip(b.iter_mut()) {
        let (x, y);
        (x, carry[0]) = a.carrying_mul(p[0], carry[0]);
        (y, carry[1]) = b.carrying_mul(p[1], carry[1]);
        let (z, w);
        (z, carry[2]) = b.carrying_mul(q[0], carry[2]);
        (w, carry[3]) = a.carrying_mul(q[1], carry[3]);
        (*a, borrow[0]) = x.borrowing_sub(y, borrow[0]);
        (*b, borrow[1]) = z.borrowing_sub(w, borrow[1]);
    }
}

/// a, b = p0 * a + p1 * b, q0 * a + q1 * b.
fn add_products([a, b]: &mut [Vec<u64>; 2], [p, q]: Steps) {
    let length = a.len().max(b.len()) + 2;
    a.resize(length, 0);
    b.resize(length, 0);
    let mut carry = [0u64; 4];
    for (a, b) in a.iter_mut().zip(b.iter_mut()) {
        let (x, y);
        (x, carry[0]) = a.carrying_mul(p[0], carry[0]);
        (y, carry[1]) = a.carrying_mul(q[0], carry[1]);
        (*a, carry[2]) = b.carrying_mul_add(p[1], x, carry[2]);
        (*b, carry[3]) = b.carrying_mul_add(q[1], y, carry[3]);
    }
    trim_list(a);
    trim_list(b);
}

/// The highest 128 bits of `a`, and the bits of `b` at the same places. Both have the same length of at
/// least two digits, and `a` has no zero at the top.
#[inline]
fn highest(a: &[u64], b: &[u64]) -> (u128, u128) {
    let n = a.len();
    let shift = a[n - 1].leading_zeros();
    let top = |x: &[u64]| {
        let high = u128::from(x[n - 1]) << 64 | u128::from(x[n - 2]);
        let below = if n > 2 && shift > 0 { x[n - 3] >> (64 - shift) } else { 0 };
        high << shift | u128::from(below)
    };
    (top(a), top(b))
}

fn times(a: &[u64], b: &[u64], limits: &Limits) -> Result<Vec<u64>> {
    let mut product = vec![0; a.len() + b.len()];
    multiply(&mut product, a, b, limits)?;
    trim_list(&mut product);
    Ok(product)
}

fn plus(mut a: Vec<u64>, b: &[u64]) -> Vec<u64> {
    a.resize(a.len().max(b.len()) + 1, 0);
    add_to(&mut a, b);
    trim_list(&mut a);
    a
}

/// `a - b` for a `b` that is not larger.
fn minus(mut a: Vec<u64>, b: &[u64]) -> Vec<u64> {
    subtract_from(&mut a, b);
    trim_list(&mut a);
    a
}

/// The bits from `place` on, and those below.
fn split(x: &[u64], place: usize) -> (Vec<u64>, Vec<u64>) {
    let (digits, shift) = (place / 64, (place % 64) as u32);
    let mut low = x[..x.len().min(digits + 1)].to_vec();
    if let Some(top) = low.get_mut(digits) {
        *top &= (1 << shift) - 1;
    }
    let mut high = x.get(digits..).unwrap_or(&[]).to_vec();
    shift_right(&mut high, shift);
    trim_list(&mut low);
    trim_list(&mut high);
    (high, low)
}

/// `x * 2^place`.
fn moved_up(x: &[u64], place: usize) -> Vec<u64> {
    let mut out = vec![0; place / 64 + x.len() + 1];
    let top = shift_left(&mut out[place / 64..], x, (place % 64) as u32);
    out[place / 64 + x.len()] = top;
    trim_list(&mut out);
    out
}

/// Quotient and remainder of numbers without zeros at the top.
fn divide_lists(a: &[u64], b: &[u64], limits: &Limits) -> Result<(Vec<u64>, Vec<u64>)> {
    if a.len() < b.len() {
        return Ok((Vec::new(), a.to_vec()));
    }
    let mut quotient = vec![0; a.len() + 1 - b.len()];
    let mut rest = vec![0; a.len() + 1];
    if let &[digit] = b {
        rest[0] = super::divide_by_digit(&mut quotient, a, &Modulus::new(digit)?);
    } else {
        divide(&mut quotient, &mut rest, a, b, limits)?;
    }
    trim_list(&mut quotient);
    trim_list(&mut rest);
    Ok((quotient, rest))
}

/// Two numbers a and b on their way through Euclid's algorithm, neither of them always the larger one.
struct Pair {
    numbers: [Vec<u64>; 2],
    /// For each number that both came from, how often it is in a and in b, without the signs. When a
    /// contains it with a plus, b contains it with a minus, and that never changes.
    columns: Vec<[Vec<u64>; 2]>,
}

impl Pair {
    /// The place of the larger number.
    fn larger(&self) -> usize {
        usize::from(compare(&self.numbers[0], &self.numbers[1]) == Ordering::Less)
    }

    /// The bits of the larger number.
    fn bits(&self) -> usize {
        self.numbers.iter().map(|x| bits(x)).max().unwrap_or(0)
    }

    fn apply(&mut self, steps: Steps) {
        let [a, b] = &mut self.numbers;
        subtract_products(a, b, steps[0], [steps[1][1], steps[1][0]]);
        self.trim();
        self.columns.iter_mut().for_each(|column| add_products(column, steps));
    }

    fn trim(&mut self) {
        self.numbers.iter_mut().for_each(trim_list);
    }

    /// Takes the smaller number from the larger one as often as that leaves `2^floor`, or as often as
    /// possible without a floor. Says whether it could.
    fn divide(&mut self, floor: Option<usize>, limits: &Limits) -> Result<bool> {
        let large = self.larger();
        let base = floor.map_or(Vec::new(), |place| moved_up(&[1], place));
        if compare(&self.numbers[large], &base) == Ordering::Less {
            return Ok(false);
        }
        let above = minus(std::mem::take(&mut self.numbers[large]), &base);
        let (quotient, rest) = divide_lists(&above, &self.numbers[1 - large], limits)?;
        self.numbers[large] = plus(rest, &base);
        for column in &mut self.columns {
            let more = times(&quotient, &column[1 - large], limits)?;
            column[large] = plus(more, &column[large]);
        }
        Ok(!quotient.is_empty())
    }

    /// The steps that the highest digits decide, or else one long division. Says whether anything changed.
    fn step(&mut self, floor: Option<usize>, limits: &Limits) -> Result<bool> {
        let large = self.larger();
        let length = self.numbers[large].len();
        if length < 2 || length > self.numbers[1 - large].len() + 1 {
            return self.divide(floor, limits);
        }
        self.numbers[1 - large].resize(length, 0);
        let (high, low) = highest(&self.numbers[large], &self.numbers[1 - large]);
        // How large a result has to be, measured like the highest 128 bits.
        let least = floor.map_or(0, |place| {
            let shift = (place + 129).saturating_sub(bits(&self.numbers[large]));
            1u128.checked_shl(shift as u32).unwrap_or(u128::MAX)
        });
        let Some(steps) = find_steps(high, low, least) else {
            self.trim();
            return self.divide(floor, limits);
        };
        self.apply(if large == 0 { steps } else { exchanged(steps) });
        Ok(true)
    }

    /// Finds the steps for the bits from `place` on alone, and applies them to all bits.
    fn upper_part(&mut self, place: usize, limits: &Limits) -> Result<()> {
        let [(a, a_low), (b, b_low)] = [0, 1].map(|i| split(&self.numbers[i], place));
        let part = halve([a, b], limits)?;
        self.numbers = part.with_lower_bits([a_low, b_low], place, limits)?;
        for column in &mut self.columns {
            *column = part.times_column(column, limits)?;
        }
        Ok(())
    }

    /// The numbers of this pair if the ones it began with had had more bits below: the numbers so far
    /// times 2^place, plus the matrix times what was below.
    fn with_lower_bits(
        &self,
        [a, b]: [Vec<u64>; 2],
        place: usize,
        limits: &Limits,
    ) -> Result<[Vec<u64>; 2]> {
        let [first, second] = &self.columns[..] else { return Ok([a, b]) };
        let combine = |i: usize, [x, y]: [&[u64]; 2], [p, q]: [&[u64]; 2]| {
            let sum = plus(moved_up(&self.numbers[i], place), &times(p, x, limits)?);
            Ok(minus(sum, &times(q, y, limits)?))
        };
        Ok([
            combine(0, [&a, &b], [&first[0], &second[0]])?,
            combine(1, [&b, &a], [&second[1], &first[1]])?,
        ])
    }

    /// The matrix of this pair times a column of another one, all without signs.
    fn times_column(&self, [s, t]: &[Vec<u64>; 2], limits: &Limits) -> Result<[Vec<u64>; 2]> {
        let [first, second] = &self.columns[..] else { return Ok([s.clone(), t.clone()]) };
        let row = |i: usize| -> Result<Vec<u64>> {
            Ok(plus(times(&first[i], s, limits)?, &times(&second[i], t, limits)?))
        };
        Ok([row(0)?, row(1)?])
    }

    /// Whether one number is so close to `2^floor` that hardly any step is left.
    fn is_done(&self, floor: usize) -> bool {
        self.numbers.iter().any(|x| bits(x) <= floor + 1)
    }

    /// Goes on until both numbers have at most `size` bits, or no step is possible above `2^floor`.
    fn reduce_to(&mut self, size: usize, floor: usize, limits: &Limits) -> Result<()> {
        while self.bits() > size && !self.is_done(floor) && self.step(Some(floor), limits)? {}
        Ok(())
    }

    /// Goes on until one number has at most one digit.
    fn run(&mut self, limits: &Limits) -> Result<()> {
        while self.numbers.iter().all(|x| x.len() > 1) {
            limits.check()?;
            if self.numbers.iter().all(|x| x.len() >= HALVES) {
                self.upper_part(self.bits() * 2 / 3, limits)?;
                self.divide(None, limits)?;
            } else {
                self.step(None, limits)?;
            }
        }
        Ok(())
    }
}

/// Reduces two numbers of n bits as far as both keep more than n / 2 bits. The columns of the result say
/// how: they are the matrix of all steps.
///
/// For a part of the bits this is right for all of them: the entries of the matrix are below 2^(n / 2),
/// so the bits that were left out can't make a result negative.
fn halve(numbers: [Vec<u64>; 2], limits: &Limits) -> Result<Pair> {
    let columns = vec![[vec![1], vec![]], [vec![], vec![1]]];
    let mut pair = Pair { numbers, columns };
    let size = pair.bits();
    let floor = size / 2 + 1;
    if size >= 64 * HALVES_INSIDE && !pair.is_done(floor) {
        limits.check()?;
        let most = size * 3 / 4 + 1;
        pair.upper_part(size / 2, limits)?;
        pair.reduce_to(most, floor, limits)?;
        // Two numbers that are still longer than that are closer together than 2^floor, and there is no
        // step left to find.
        if (floor + 3..=most).contains(&pair.bits()) && !pair.is_done(floor) {
            pair.upper_part(2 * floor + 1 - pair.bits(), limits)?;
        }
    }
    pair.reduce_to(0, floor, limits)?;
    Ok(pair)
}

/// The greatest common divisor of two numbers without zeros at the top.
pub(crate) fn gcd(a: &[u64], b: &[u64], limits: &Limits) -> Result<Vec<u64>> {
    let mut pair = Pair { numbers: [a.to_vec(), b.to_vec()], columns: Vec::new() };
    pair.run(limits)?;
    let [a, b] = &pair.numbers;
    Ok(match (&a[..], &b[..]) {
        ([], x) | (x, []) => x.to_vec(),
        ([word], x) | (x, [word]) => {
            vec![gcd_words(*word, remainder_by_digit(x, &Modulus::new(*word)?))]
        }
        _ => unreachable!("one number has at most one digit"),
    })
}

/// The greatest common divisor g, and an s with s * a = g modulo b: whether s is negative, and its digits.
/// It is the smallest one in size when `b` is not a divisor of `a`.
pub(crate) fn cofactors(
    a: &[u64],
    b: &[u64],
    limits: &Limits,
) -> Result<(Vec<u64>, bool, Vec<u64>)> {
    let columns = vec![[vec![1], vec![]]];
    let mut pair = Pair { numbers: [a.to_vec(), b.to_vec()], columns };
    pair.run(limits)?;
    while pair.numbers.iter().all(|x| !x.is_empty()) {
        if let ([x], [y]) = (&pair.numbers[0][..], &pair.numbers[1][..]) {
            let (answer, steps) = all_steps(*x, *y);
            pair.numbers = answer.map(|x| if x == 0 { vec![] } else { vec![x] });
            pair.columns.iter_mut().for_each(|column| add_products(column, steps));
        } else {
            pair.divide(None, limits)?;
        }
    }
    let Pair { numbers: [a, b], mut columns } = pair;
    let [s, t] = columns.pop().unwrap_or_default();
    Ok(if a.is_empty() { (b, true, t) } else { (a, false, s) })
}

/// The first remainder of Euclid's algorithm for m and a smaller a that is not above `most`, and the t
/// for which it is t * a modulo m: whether t is negative, the remainder, and the digits of t.
pub(crate) fn halfway(
    m: &[u64],
    a: &[u64],
    most: &[u64],
    limits: &Limits,
) -> Result<(bool, Vec<u64>, Vec<u64>)> {
    let columns = vec![[vec![], vec![1]]];
    let mut pair = Pair { numbers: [m.to_vec(), a.to_vec()], columns };
    // Everything from 2^floor on is above `most`, so the steps up to there can't go too far.
    let floor = bits(most);
    while pair.numbers.iter().all(|x| x.len() > 1 && bits(x) > floor + 1) {
        limits.check()?;
        if pair.numbers.iter().all(|x| x.len() >= HALVES && bits(x) > floor + 64) {
            // Of the bits from `place` on, at least half are left, which is down to 2^floor.
            let place = (2 * floor + 2).saturating_sub(pair.bits());
            pair.upper_part(place, limits)?;
        }
        if !pair.step(Some(floor), limits)? {
            break;
        }
    }
    while compare(&pair.numbers[1 - pair.larger()], most) == Ordering::Greater {
        pair.divide(None, limits)?;
    }
    let small = 1 - pair.larger();
    let [remainder, t] = [&mut pair.numbers, &mut pair.columns[0]].map(|x| x[small].clone());
    Ok((small == 0, remainder, t))
}

/// Euclid's algorithm for two words that are not zero, until one of them is.
fn all_steps(mut a: u64, mut b: u64) -> ([u64; 2], Steps) {
    let mut steps = [[1, 0], [0, 1]];
    loop {
        let quotient = a / b;
        a -= quotient * b;
        steps[0] = [steps[0][0] + quotient * steps[1][0], steps[0][1] + quotient * steps[1][1]];
        if a == 0 {
            return ([a, b], steps);
        }
        let quotient = b / a;
        b -= quotient * a;
        steps[1] = [steps[1][0] + quotient * steps[0][0], steps[1][1] + quotient * steps[0][1]];
        if b == 0 {
            return ([a, b], steps);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::digits::trim;
    use sorrel_base::Random;

    /// Euclid's algorithm with one long division after the other.
    fn slow(a: &[u64], b: &[u64]) -> Vec<u64> {
        let (mut a, mut b) = (trim(a).to_vec(), trim(b).to_vec());
        while !b.is_empty() {
            let rest = divide_lists(&a, &b, &Limits::none()).unwrap().1;
            a = std::mem::replace(&mut b, rest);
        }
        a
    }

    fn check(a: &[u64], b: &[u64]) {
        let none = Limits::none();
        let (a, b) = (trim(a), trim(b));
        let g = slow(a, b);
        let what = format!("{} and {} digits", a.len(), b.len());
        assert!(gcd(a, b, &none).unwrap() == g, "{what}");
        if a.is_empty() || b.is_empty() {
            return;
        }
        let (h, is_negative, s) = cofactors(a, b, &none).unwrap();
        assert!(h == g, "{what}");
        // s * a - g, or -(s * a) - g, has to be a multiple of b.
        let product = times(&s, a, &none).unwrap();
        let mut rest = divide_lists(&product, b, &none).unwrap().1;
        if is_negative && !rest.is_empty() {
            rest = minus(b.to_vec(), &rest);
        }
        assert!(rest == divide_lists(&g, b, &none).unwrap().1, "{what}");
        assert!(bits(&s) <= bits(b).max(1), "{what}");
    }

    /// Two numbers with a common factor.
    fn numbers(
        random: &mut Random,
        lengths: [usize; 2],
        shared: usize,
        kind: usize,
    ) -> [Vec<u64>; 2] {
        let mut g = random.digits(shared, kind);
        g.push(1);
        lengths.map(|n| times(&random.digits(n, kind), &g, &Limits::none()).unwrap())
    }

    #[test]
    fn common_factors() {
        let mut random = Random::new(1);
        for lengths in [[1, 1], [2, 1], [2, 2], [3, 2], [9, 9], [40, 38], [61, 7]] {
            for i in 0..9 {
                let [a, b] = numbers(&mut random, lengths, [0, 1, 5][i / 3], i % 3);
                check(&a, &b);
                check(&b, &a);
                // Without the digit at the top, there may be no common factor at all.
                check(&a[..a.len().max(1) - 1], &b);
            }
        }
        check(&[], &[]);
        check(&[5], &[]);
        check(&[], &[5, 7]);
    }

    /// Two numbers with these two among the remainders of Euclid's algorithm.
    fn steps_before(mut pair: [Vec<u64>; 2], random: &mut Random) -> [Vec<u64>; 2] {
        for _ in 0..random.below(70) {
            let [a, b] = pair;
            let up = plus(times(&a, &[1 + random.word() % 3], &Limits::none()).unwrap(), &b);
            pair = [up, a];
        }
        pair
    }

    /// At some point of Euclid's algorithm, one number is nearly a multiple of the other, and only the
    /// lowest digits decide the quotient.
    #[test]
    fn close_quotients() {
        let mut random = Random::new(3);
        for i in 0..600 {
            let small = random.digits(2 + i % 3, 0);
            let multiple = times(&small, &[1 + random.word() % 5], &Limits::none()).unwrap();
            let little = random.digits(1, 0);
            let near = if i % 2 == 0 { plus(multiple, &little) } else { minus(multiple, &little) };
            let [a, b] = steps_before([near, small], &mut random);
            check(&a, &b);
        }
    }

    #[test]
    fn long_numbers() {
        let mut random = Random::new(2);
        for lengths in [[300, 299], [700, 650], [900, 300]] {
            for kind in 0..3 {
                let [a, b] = numbers(&mut random, lengths, 20, kind);
                check(&a, &b);
            }
        }
    }

    #[test]
    fn neighbours_in_fibonaccis_sequence() {
        // Every quotient is 1, which takes the most steps.
        let (mut a, mut b) = (vec![1], vec![1]);
        for _ in 0..40_000 {
            let next = plus(a, &b);
            a = std::mem::replace(&mut b, next);
        }
        check(&a, &b);
    }

    /// Two numbers whose upper parts are equal leave nothing to do for a search that sees only these.
    #[test]
    fn numbers_close_together() {
        let mut random = Random::new(6);
        for n in [3, 40, 200, 900] {
            let mut a = random.digits(n, 0);
            a.push(9);
            let mut half = a.clone();
            shift_right(&mut half, 1);
            trim_list(&mut half);
            let near =
                [minus(a.clone(), &[1]), minus(a.clone(), &[0, 77, 3]), half.clone(), a.clone()];
            for b in near.into_iter().chain([minus(half.clone(), &[5]), plus(half, &[5])]) {
                check(&a, &b);
                check(&b, &a);
                check_halfway(&a, &b, &a[n / 2..]);
                check_halfway(&a, &b, &[7]);
            }
        }
    }

    /// Two numbers for which Euclid's algorithm finds quotients of all sizes, also of many digits. Between
    /// random numbers nearly all quotients are small.
    fn with_long_quotients(random: &mut Random, digits: usize) -> [Vec<u64>; 2] {
        let longest = 1 + random.below(digits / 2);
        let (mut a, mut b) = (vec![3], vec![1]);
        while a.len() < digits {
            let length = if random.below(20) == 0 { longest } else { 1 };
            let mut quotient = some_digits(random, length, 0);
            quotient.resize(quotient.len().max(1), 1);
            let next = plus(times(&quotient, &a, &Limits::none()).unwrap(), &b);
            b = std::mem::replace(&mut a, next);
        }
        [a, b]
    }

    #[test]
    fn long_quotients() {
        let mut random = Random::new(8);
        for _ in 0..60 {
            let digits = 100 + random.below(400);
            let [a, b] = with_long_quotients(&mut random, digits);
            check(&a, &b);
            let place = random.below(a.len());
            check_halfway(&a, &b, &a[place..]);
        }
    }

    #[test]
    fn halves_keep_the_common_divisor() {
        let mut random = Random::new(3);
        for n in [3, 50, 120, 400] {
            let [a, b] = numbers(&mut random, [n, n], 1, 0);
            let pair = halve([a.clone(), b.clone()], &Limits::none()).unwrap();
            let floor = bits(&a).max(bits(&b)) / 2 + 1;
            assert!(pair.numbers.iter().all(|x| bits(x) > floor), "{n} digits");
            assert!(pair.numbers.iter().any(|x| bits(x) <= floor + 128), "{n} digits");
            check_matrix(&pair, &a, &b);
        }
    }

    /// The matrix has to give the new numbers from the old ones, and to have the determinant 1.
    fn check_matrix(pair: &Pair, a: &[u64], b: &[u64]) {
        let [[m00, m10], [m01, m11]] = &pair.columns[..] else { panic!() };
        let product = |x, y| times(x, y, &Limits::none()).unwrap();
        assert!(minus(product(m00, a), &product(m01, b)) == pair.numbers[0]);
        assert!(minus(product(m11, b), &product(m10, a)) == pair.numbers[1]);
        assert!(minus(product(m00, m11), &product(m01, m10)) == [1]);
    }

    /// Compares with one long division after the other.
    fn check_halfway(m: &[u64], a: &[u64], most: &[u64]) {
        let none = Limits::none();
        let (mut old, mut new) = ([m.to_vec(), vec![]], [a.to_vec(), vec![1]]);
        let mut is_negative = false;
        while compare(&new[0], most) == Ordering::Greater {
            let (quotient, rest) = divide_lists(&old[0], &new[0], &none).unwrap();
            let t = plus(times(&quotient, &new[1], &none).unwrap(), &old[1]);
            old = std::mem::replace(&mut new, [rest, t]);
            is_negative = !is_negative;
        }
        let answer = halfway(m, a, most, &none).unwrap();
        let [remainder, t] = new;
        assert!(answer == (is_negative, remainder, t), "{} digits, {most:?}", m.len());
    }

    /// Some digits, of which the highest one may be short.
    fn some_digits(random: &mut Random, count: usize, kind: usize) -> Vec<u64> {
        let mut digits = random.digits(count, kind);
        if let Some(top) = digits.last_mut() {
            *top >>= random.below(64);
        }
        trim_list(&mut digits);
        digits
    }

    #[test]
    fn remainders_on_the_way() {
        let mut random = Random::new(5);
        for (n, tries) in [(1, 60), (2, 60), (3, 30), (9, 30), (60, 9), (700, 4)] {
            for i in 0..tries {
                let mut m = some_digits(&mut random, n, i % 3);
                m.push(1);
                let size = 1 + random.below(n);
                let a = some_digits(&mut random, size, 0);
                let a = divide_lists(&a, &m, &Limits::none()).unwrap().1;
                let size = random.below(n + 1);
                check_halfway(&m, &a, &some_digits(&mut random, size, i % 2));
            }
        }
        check_halfway(&[7], &[], &[]);
        check_halfway(&[7], &[3], &[]);
    }

    #[test]
    fn words() {
        let mut random = Random::new(4);
        for _ in 0..1000 {
            let (a, b) = (random.word() >> random.below(64), random.word() >> random.below(64));
            let g = gcd_words(a, b);
            assert_eq!(slow(&[a], &[b]), trim(&[g]));
        }
    }
}
