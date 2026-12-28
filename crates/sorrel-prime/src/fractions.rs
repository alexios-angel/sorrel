//! Continued fractions of rationals and of quadratic irrationals, and Egyptian fractions.

use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use std::collections::HashMap;

/// The terms of the continued fraction of (p + sqrt(d)) / q, one after another. They end for a
/// rational number, where d is zero or a square, and go on for ever for any other.
///
/// ```
/// use sorrel_base::{Limits, Result};
/// use sorrel_int::Integer;
/// use sorrel_prime::ContinuedFraction;
/// // The square root of 7.
/// let terms = ContinuedFraction::new(&Integer::ZERO, &Integer::ONE, &Integer::from(7), &Limits::none())?;
/// let first: Result<Vec<Integer>> = terms.take(6).collect();
/// assert_eq!(first?, [2, 1, 1, 1, 4, 1].map(Integer::from));
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub struct ContinuedFraction(Rest);

/// What is left of a number, turned upside down after each term.
enum Rest {
    /// The numbers above and below the line. The one below is zero when the terms have ended.
    Rational(Integer, Integer),
    /// (p + sqrt(d)) / q or (p - sqrt(d)) / q, where q divides d - p^2.
    Quadratic {
        p: Integer,
        q: Integer,
        d: Integer,
        /// The whole part of the root, with its sign.
        root: Integer,
    },
}

impl ContinuedFraction {
    /// Refuses a number below zero under the root, and zero below the line.
    pub fn new(
        p: &Integer,
        q: &Integer,
        d: &Integer,
        limits: &Limits,
    ) -> Result<ContinuedFraction> {
        if d.is_negative() {
            return Err(Error::invalid("a continued fraction of a number that is not real"));
        }
        if q.is_zero() {
            return Err(Error::invalid("a continued fraction with zero below the line"));
        }
        let (root, is_square) = d.root(2, limits)?;
        if is_square {
            let x = Fraction::new(p + root, q.clone())?;
            return Ok(ContinuedFraction(Rest::Rational(
                x.numerator().clone(),
                x.denominator().clone(),
            )));
        }
        // Every step needs q to divide d - p^2, which scaling by q brings about. The root is then
        // taken q times, so below zero it changes sides: (p + sqrt(d)) / q is
        // (p q - sqrt(d q^2)) / q^2.
        if (d - p * p).checked_quotient(q).is_some() {
            return Ok(ContinuedFraction(Rest::Quadratic {
                p: p.clone(),
                q: q.clone(),
                d: d.clone(),
                root,
            }));
        }
        let (p, d, below) = (p * q, d * q * q, q * q);
        let (root, _) = d.root(2, limits)?;
        // A root that is taken away rounds the other way, because it is never whole itself.
        let root = if q.is_negative() { -root - 1 } else { root };
        Ok(ContinuedFraction(Rest::Quadratic { p, q: below, d, root }))
    }
}

impl Iterator for ContinuedFraction {
    type Item = Result<Integer>;

    fn next(&mut self) -> Option<Result<Integer>> {
        match &mut self.0 {
            Rest::Rational(_, below) if below.is_zero() => None,
            Rest::Rational(above, below) => Some(above.div_rem(below).map(|(term, left)| {
                *above = std::mem::replace(below, left);
                term
            })),
            Rest::Quadratic { p, q, d, root } => {
                Some(whole_part(&*p + &*root, q).inspect(|term| {
                    *p = term * &*q - &*p;
                    *q = (&*d - &*p * &*p).exact_quotient(q);
                }))
            }
        }
    }
}

/// The whole part of a number that is never whole, from the whole part `above` of its numerator.
/// Dividing by a negative number rounds the numerator the other way, so it is turned around first.
fn whole_part(above: Integer, q: &Integer) -> Result<Integer> {
    match q.is_negative() {
        false => Ok(above.div_rem(q)?.0),
        true => Ok((-above - 1).div_rem(&-q.clone())?.0),
    }
}

/// The terms of the continued fraction of (p + sqrt(d)) / q, and the part that repeats for ever.
///
/// A rational number has no repeating part. Every other number of this kind has one (Lagrange,
/// 1770), which is found as soon as a pair (p, q) comes back.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// let (terms, period) =
///     sorrel_prime::continued_fraction(&Integer::from(3), &Integer::from(2), &Integer::from(7), &Limits::none())
///         .unwrap();
/// let values = |x: Vec<Integer>| -> Vec<i64> { x.iter().map(|t| t.to_i64().unwrap()).collect() };
/// assert_eq!((values(terms), values(period)), (vec![2], vec![1, 4, 1, 1]));
/// ```
pub fn continued_fraction(
    p: &Integer,
    q: &Integer,
    d: &Integer,
    limits: &Limits,
) -> Result<(Vec<Integer>, Vec<Integer>)> {
    let mut rest = ContinuedFraction::new(p, q, d, limits)?;
    let mut terms: Vec<Integer> = Vec::new();
    let mut seen: HashMap<(Integer, Integer), usize> = HashMap::new();
    // A period can be about as long as the root of d, so its memory is asked for as it doubles.
    let mut rooms = Vec::new();
    loop {
        limits.check()?;
        if terms.len() >= 1024 && terms.len().is_power_of_two() {
            rooms.push(limits.room(terms.len().saturating_mul(256 + d.bits()))?);
        }
        if let Rest::Quadratic { p, q, .. } = &rest.0
            && let Some(first) = seen.insert((p.clone(), q.clone()), terms.len())
        {
            let period = terms.split_off(first);
            return Ok((terms, period));
        }
        let Some(term) = rest.next() else { return Ok((terms, Vec::new())) };
        terms.push(term?);
    }
}

/// The fractions that the terms of a continued fraction come to, one after another. The terms need
/// not be whole.
///
/// ```
/// use sorrel_int::Fraction;
/// use sorrel_prime::Convergents;
/// let mut found = Convergents::default();
/// assert_eq!(found.add(&Fraction::from(3))?, Fraction::from(3));
/// assert_eq!(found.add(&Fraction::from(7))?, Fraction::new(22, 7)?);
/// assert_eq!(found.add(&Fraction::from(16))?, Fraction::new(355, 113)?);
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub struct Convergents {
    /// The numbers above and below the line of the last fraction, and of the one before.
    last: (Fraction, Fraction),
    before: (Fraction, Fraction),
}

impl Default for Convergents {
    /// Before the first term.
    fn default() -> Self {
        let (zero, one) = (Fraction::from(0), Fraction::from(1));
        Convergents { last: (one.clone(), zero.clone()), before: (zero, one) }
    }
}

impl Convergents {
    /// The fraction up to one more term. Terms below one can lead to a division by zero.
    pub fn add(&mut self, term: &Fraction) -> Result<Fraction> {
        let above = &self.before.0 + &(term * &self.last.0);
        let below = &self.before.1 + &(term * &self.last.1);
        self.before = std::mem::replace(&mut self.last, (above, below));
        Ok(&self.last.0 * &self.last.1.inverse()?)
    }
}

/// How to write a fraction below one as a sum of unit fractions that are all different.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Egyptian {
    /// The largest unit fraction that fits, again and again (Fibonacci, 1202).
    Greedy,
    /// Begins with equal parts, and puts 1/(k + 1) and 1/(k (k + 1)) for the second of two equal
    /// ones (Graham and Jewett; Beeckmans, "The splitting algorithm for Egyptian fractions",
    /// Journal of Number Theory 43, 1993, proves that it ends). The numbers become huge.
    GrahamJewett,
    /// The same, but two equal parts become one if that is possible, and otherwise two smaller ones
    /// (Takenouchi, 1921).
    Takenouchi,
    /// Takes off 1/(a b), where a is the inverse of the number above the line modulo b, the one
    /// below it (Golomb, "An algebraic algorithm for the representation problems of the Ahmes
    /// papyrus", American Mathematical Monthly 69, 1962).
    Golomb,
}

/// The denominators of different unit fractions that add up to a positive rational number. What is
/// above one is taken off as 1 + 1/2 + 1/3 and so on by every method.
///
/// ```
/// use sorrel_base::{Limits, Result};
/// use sorrel_int::Fraction;
/// use sorrel_prime::{Egyptian, egyptian_fraction};
/// let x = Fraction::new(3, 7)?;
/// let parts = |method| -> Result<Vec<i64>> {
///     let parts = egyptian_fraction(&x, method, &Limits::none())?;
///     Ok(parts.iter().map(|d| d.to_i64().unwrap()).collect())
/// };
/// assert_eq!(parts(Egyptian::Greedy)?, [3, 11, 231]);
/// assert_eq!(parts(Egyptian::Takenouchi)?, [4, 7, 28]);
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn egyptian_fraction(x: &Fraction, method: Egyptian, limits: &Limits) -> Result<Vec<Integer>> {
    if x.is_zero() || x.is_negative() {
        return Err(Error::invalid("an Egyptian fraction of a number that is not positive"));
    }
    let (above, below) = (x.numerator(), x.denominator());
    if below.is_one() && above == &Integer::from(2) {
        return Ok([1, 2, 3, 6].iter().map(|&d| Integer::from(d)).collect());
    }
    if above == &(below + 1) {
        return Ok(vec![Integer::ONE, below.clone()]);
    }
    let (mut parts, rest) = harmonic(x, limits)?;
    let (above, below) = (rest.numerator(), rest.denominator());
    if above.is_zero() {
        return Ok(parts);
    }
    match method {
        Egyptian::Greedy => greedy(above.clone(), below.clone(), &mut parts, limits)?,
        Egyptian::Golomb => parts.extend(by_inverses(above.clone(), below.clone(), limits)?),
        Egyptian::Takenouchi if *above == 3 => parts.extend(three_over(below)),
        Egyptian::Takenouchi | Egyptian::GrahamJewett => {
            parts.extend(split_equal_parts((above, below), method, limits)?);
        }
    }
    Ok(parts)
}

/// Takes 1, 1/2, 1/3 and so on from the number as long as they fit, which every method agrees on.
fn harmonic(x: &Fraction, limits: &Limits) -> Result<(Vec<Integer>, Fraction)> {
    let mut parts = Vec::new();
    let mut rest = x.clone();
    let mut step = Integer::ONE;
    while let Ok(unit) = Fraction::new(Integer::ONE, step.clone()) {
        limits.check()?;
        let left = &rest - &unit;
        if left.is_negative() {
            return Ok((parts, rest));
        }
        parts.push(step.clone());
        (rest, step) = (left, step + 1);
    }
    Ok((parts, rest))
}

/// The greedy steps for a fraction below one: the next denominator is the one just large enough.
fn greedy(above: Integer, below: Integer, parts: &mut Vec<Integer>, limits: &Limits) -> Result<()> {
    let (mut above, mut below) = (above, below);
    while !above.is_one() {
        limits.check()?;
        let step = below.div_rem(&above)?.0 + 1;
        let left = &above * &step - &below;
        let whole = Fraction::new(left, below * step.clone())?;
        parts.push(step);
        (above, below) = (whole.numerator().clone(), whole.denominator().clone());
        if above.is_zero() {
            return Ok(());
        }
    }
    parts.push(below);
    Ok(())
}

/// Golomb's steps. With a x = 1 + b c, the fraction x / b is c / a + 1 / (a b), and c is below x.
fn by_inverses(above: Integer, below: Integer, limits: &Limits) -> Result<Vec<Integer>> {
    let (mut above, mut below) = (above, below);
    let (mut parts, mut rooms) = (Vec::new(), Vec::new());
    while !above.is_one() {
        limits.check()?;
        // There can be as many parts as the number above the line says.
        if parts.len() >= 1024 && parts.len().is_power_of_two() {
            rooms.push(limits.room(parts.len().saturating_mul(64 + below.bits() / 4))?);
        }
        let inverse = above.inverse_mod(&below)?;
        parts.push(&inverse * &below);
        above = (&above * &inverse - 1).exact_quotient(&below);
        below = inverse;
    }
    parts.push(below);
    parts.sort_unstable();
    Ok(parts)
}

/// 3/n for an n that 3 doesn't divide, as Takenouchi writes it: 1/(n/2) + 1/n for an even n, and
/// 1/m + 1/n + 1/(m n) with m = (n + 1) / 2 for an odd one.
fn three_over(n: &Integer) -> Vec<Integer> {
    let half = &(n + 1) >> 1;
    match n.is_even() {
        true => vec![half, n.clone()],
        false => vec![half.clone(), n.clone(), half * n],
    }
}

/// Begins with as many equal parts as the number above the line says, and changes the first two
/// that are equal until all are different.
fn split_equal_parts(
    (above, below): (&Integer, &Integer),
    method: Egyptian,
    limits: &Limits,
) -> Result<Vec<Integer>> {
    let count = above.to_usize().unwrap_or(usize::MAX);
    let mut rooms = vec![limits.room(count.saturating_mul(32 + below.bits() / 8))?];
    let mut parts = vec![below.clone(); count];
    while let Some(place) = parts.windows(2).position(|pair| pair[0] == pair[1]) {
        limits.check()?;
        let k = parts.remove(place + 1);
        let half = &(&k + 1) >> 1;
        let new = match (method, k.is_even()) {
            (Egyptian::Takenouchi, true) => vec![half],
            (Egyptian::Takenouchi, false) => vec![&k * &half, half],
            _ => vec![k.clone(), &k + 1, &k * &(&k + 1)],
        };
        parts.remove(place);
        for part in new {
            rooms.push(limits.room(32 + part.bits() / 8)?);
            parts.insert(parts.partition_point(|other| *other < part), part);
        }
    }
    Ok(parts)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The terms of a rational number give it back, and so do the convergents.
    #[test]
    fn rationals_and_their_convergents() {
        let none = Limits::none();
        for above in -20i64..20 {
            for below in 1i64..20 {
                let x = Fraction::new(above, below).unwrap();
                let (above, below) = (Integer::from(above), Integer::from(below));
                let (terms, period) =
                    continued_fraction(&above, &below, &Integer::ZERO, &none).unwrap();
                assert!(period.is_empty() && terms.iter().skip(1).all(|t| *t > 0), "{x}");
                let mut found = Convergents::default();
                let all = terms.into_iter().map(|t| found.add(&Fraction::from(t)).unwrap());
                assert_eq!(all.last(), Some(x));
            }
        }
    }

    /// The convergents of the square root of 2 come closer and closer, from both sides in turn.
    #[test]
    fn convergents_of_a_root() {
        let two = Fraction::from(2);
        let terms = ContinuedFraction::new(
            &Integer::ZERO,
            &Integer::ONE,
            &Integer::from(2),
            &Limits::none(),
        );
        let mut found = Convergents::default();
        for (place, term) in terms.unwrap().take(40).enumerate() {
            let x = found.add(&Fraction::from(term.unwrap())).unwrap();
            let far = &(&x * &x) - &two;
            assert_eq!(far.is_negative(), place % 2 == 0, "{x}");
            // They are p / q with p^2 - 2 q^2 = 1 or -1.
            assert_eq!(far.numerator().abs(), Integer::ONE, "{x}");
        }
    }

    /// The continued fraction of (p + sqrt(d)) / q as plain numbers.
    fn number(p: i64, q: i64, d: i64) -> Result<(Vec<i64>, Vec<i64>)> {
        let found = continued_fraction(
            &Integer::from(p),
            &Integer::from(q),
            &Integer::from(d),
            &Limits::none(),
        )?;
        let values =
            |x: &[Integer]| -> Vec<i64> { x.iter().map(|t| t.to_i64().unwrap()).collect() };
        Ok((values(&found.0), values(&found.1)))
    }

    /// Square roots, whose periods are known.
    #[test]
    fn roots_of_small_numbers() {
        let known: [(i64, &[i64], &[i64]); 5] = [
            (2, &[1], &[2]),
            (3, &[1], &[1, 2]),
            (7, &[2], &[1, 1, 1, 4]),
            (13, &[3], &[1, 1, 1, 1, 6]),
            (16, &[4], &[]),
        ];
        for (d, first, period) in known {
            let found = number(0, 1, d).unwrap();
            assert_eq!(found, (first.to_vec(), period.to_vec()), "sqrt {d}");
        }
    }

    /// p, q and d of (p + sqrt(d)) / q, the terms before the period, and the period.
    type Known = (i64, i64, i64, &'static [i64], &'static [i64]);

    /// The golden ratio, numbers below zero, and numbers with a negative number below the line.
    #[test]
    fn edges_of_continued_fractions() {
        let known: [Known; 6] = [
            (1, 2, 5, &[], &[1]),
            (-1, 2, 5, &[0], &[1]),
            // (1 - sqrt(5)) / 2 is below zero, and has the terms -1, 2 and then 1 for ever.
            (-1, -2, 5, &[-1, 2], &[1]),
            (-3, 2, 7, &[-1], &[1, 4, 1, 1]),
            (1, -3, 2, &[-1, 5], &[8, 4]),
            (5, -7, 11, &[-2, 1, 4], &[3, 6]),
        ];
        for (p, q, d, first, period) in known {
            let found = number(p, q, d).unwrap();
            assert_eq!(found, (first.to_vec(), period.to_vec()), "({p} + sqrt {d}) / {q}");
        }
        assert!(number(0, 0, 5).is_err() && number(1, 2, -5).is_err());
    }

    /// Every Egyptian fraction adds up to the number it came from, with different denominators.
    #[test]
    fn egyptian_fractions_add_up() {
        let none = Limits::none();
        let methods =
            [Egyptian::Greedy, Egyptian::GrahamJewett, Egyptian::Takenouchi, Egyptian::Golomb];
        let fractions = || (1i64..12).flat_map(|b| (1..=b).map(move |a| (a, b)));
        for method in methods {
            // The numbers of Graham and Jewett's method are too long to be quick for more parts.
            let most = if method == Egyptian::GrahamJewett { 5 } else { 11 };
            fractions().filter(|x| x.0 <= most).for_each(|x| check_parts(x, method));
        }
        // A number above one begins with 1 + 1/2 + 1/3 and so on, and the denominators of that sum
        // grow as fast as its length, so only small ones are quick.
        for x in [(3, 2), (2, 1), (7, 3), (3, 1), (9, 2)] {
            check_parts(x, Egyptian::Greedy);
        }
        for x in [Fraction::from(0), Fraction::new(-1, 2).unwrap()] {
            assert!(methods.iter().all(|&method| egyptian_fraction(&x, method, &none).is_err()));
        }
    }

    /// 8/3 and 3/7, whose parts SymPy names in its documentation.
    #[test]
    fn known_egyptian_fractions() {
        let parts = |above: i64, below: i64, method| -> Vec<i64> {
            let x = Fraction::new(above, below).unwrap();
            let parts = egyptian_fraction(&x, method, &Limits::none()).unwrap();
            parts.iter().map(|d| d.to_i64().unwrap()).collect()
        };
        assert_eq!(parts(8, 3, Egyptian::Greedy), [1, 2, 3, 4, 5, 6, 7, 14, 420]);
        let golomb = [1, 2, 3, 4, 5, 6, 7, 14, 574, 2788, 6460, 11590, 33062, 113820];
        assert_eq!(parts(8, 3, Egyptian::Golomb), golomb);
        assert_eq!(parts(3, 7, Egyptian::GrahamJewett), [7, 8, 9, 56, 57, 72, 3192]);
        assert_eq!(parts(3, 7, Egyptian::Takenouchi), [4, 7, 28]);
        assert_eq!(parts(3, 7, Egyptian::Golomb), [3, 15, 35]);
    }

    /// The unit fractions of one number add up to it, and no denominator comes twice.
    fn check_parts((above, below): (i64, i64), method: Egyptian) {
        let x = Fraction::new(above, below).unwrap();
        let parts = egyptian_fraction(&x, method, &Limits::none()).unwrap();
        let sum = parts.iter().try_fold(Fraction::from(0), |sum, part| {
            Ok::<Fraction, Error>(&sum + &Fraction::new(Integer::ONE, part.clone())?)
        });
        assert_eq!(sum.unwrap(), x, "{method:?}: {x} gave {parts:?}");
        assert!(parts.windows(2).all(|pair| pair[0] < pair[1]), "{method:?}: {x} gave {parts:?}");
    }
}
