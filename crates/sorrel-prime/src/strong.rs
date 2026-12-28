//! The strong tests of Miller and Rabin, and of Lucas, for long numbers.

use sorrel_base::{Limits, Result};
use sorrel_int::{Integer, Montgomery, Scratch};

/// The strong test of an odd n above the base (Miller 1976, Rabin 1980): n - 1 = d 2^s with an odd
/// d, and the base to the power d is 1, or one of its squarings before the s-th is -1.
pub(crate) fn passes_base(n: &Integer, base: &Integer, limits: &Limits) -> Result<bool> {
    let minus_one = n - 1;
    let twos = minus_one.trailing_zeros();
    let mut x = base.power_mod(&(&minus_one >> twos), n, limits)?;
    if x.is_one() || x == minus_one {
        return Ok(true);
    }
    for _ in 1..twos {
        x = x.multiply(&x, limits)?.div_rem_within(n, limits)?.1;
        if x == minus_one {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The two strong tests of Baillie, Pomerance, Selfridge and Wagstaff, to base 2 and of Lucas, for
/// an odd n above 1 without small factors. Both work with residues in Montgomery's form.
pub(crate) fn passes_bpsw(n: &Integer, limits: &Limits) -> Result<bool> {
    let field = Montgomery::new(n, limits)?;
    let mut scratch = field.scratch();
    Ok(passes_base_two(&field, n, &mut scratch, limits)?
        && passes_lucas(&field, n, &mut scratch, limits)?)
}

/// The strong test to base 2. Each step of the power is a square, and a sum for the bits that are
/// set, which costs less than the products of the general power.
fn passes_base_two(
    field: &Montgomery,
    n: &Integer,
    scratch: &mut Scratch,
    limits: &Limits,
) -> Result<bool> {
    let minus_one = n - 1;
    let twos = minus_one.trailing_zeros();
    let d = &minus_one >> twos;
    let (one, minus) = (field.enter(&Integer::ONE)?, field.enter(&minus_one)?);
    let (mut x, mut copy) = (one.clone(), one.clone());
    for place in (0..d.bits()).rev() {
        if place % 64 == 0 {
            limits.check()?;
        }
        field.square(&mut x, scratch)?;
        if d.bit(place) {
            copy.copy_from_slice(&x);
            field.add(&mut x, &copy)?;
        }
    }
    let mut is_passed = x == one || x == minus;
    for _ in 1..twos {
        field.square(&mut x, scratch)?;
        is_passed |= x == minus;
    }
    Ok(is_passed)
}

/// Selfridge's Q = (1 - D) / 4 for the first D of 5, -7, 9, -11, ... whose Jacobi symbol is -1.
/// Nothing if a D shows a factor, or if n is a square, which has no such D.
fn selfridge(n: &Integer, limits: &Limits) -> Result<Option<i64>> {
    if n.is_square() {
        return Ok(None);
    }
    let mut d = 5i64;
    loop {
        limits.check()?;
        match Integer::from(d).jacobi(n)? {
            -1 => return Ok(Some((1 - d) / 4)),
            0 => return Ok(None),
            _ => d = if d > 0 { -d - 2 } else { -d + 2 },
        }
    }
}

/// The strong Lucas test with Selfridge's parameters and P = 1: n + 1 = d 2^s with an odd d, and
/// U_d is 0, or V_(d 2^r) is 0 for some r below s (Baillie and Wagstaff, "Lucas pseudoprimes",
/// Mathematics of Computation 35, 1980).
///
/// Only V and the powers of Q are computed, with three or four products for each bit of d (Joye and
/// Quisquater, "Efficient computation of full Lucas sequences", Electronics Letters 32, 1996). U_d
/// is 0 when D U_d = 2 V_(d+1) - V_d is, as D has no factor in common with n.
fn passes_lucas(
    field: &Montgomery,
    n: &Integer,
    scratch: &mut Scratch,
    limits: &Limits,
) -> Result<bool> {
    let Some(q) = selfridge(n, limits)? else { return Ok(false) };
    let plus_one = n + 1;
    let twos = plus_one.trailing_zeros();
    let d = &plus_one >> twos;
    let mut chain = Chain::new(field, q)?;
    for place in (0..d.bits() - 1).rev() {
        if place % 64 == 0 {
            limits.check()?;
        }
        chain.step(field, scratch, d.bit(place))?;
    }
    chain.other.copy_from_slice(&chain.next);
    field.add(&mut chain.other, &chain.next)?;
    let mut is_passed = chain.other == chain.v || chain.v.iter().all(|&digit| digit == 0);
    for _ in 1..twos {
        chain.double(field, scratch)?;
        is_passed |= chain.v.iter().all(|&digit| digit == 0);
    }
    Ok(is_passed)
}

/// V_k, V_(k+1) and Q^k of the sequences of Lucas with P = 1, as residues, and room for two more.
struct Chain {
    v: Vec<u64>,
    next: Vec<u64>,
    power: Vec<u64>,
    q: Vec<u64>,
    spare: Vec<u64>,
    other: Vec<u64>,
}

impl Chain {
    /// The chain for k = 1: V_1 = P = 1, V_2 = P^2 - 2 Q, and Q.
    fn new(field: &Montgomery, q: i64) -> Result<Chain> {
        let enter = |x: i64| field.enter(&Integer::from(x));
        let (v, next, q) = (enter(1)?, enter(1 - 2 * q)?, enter(q)?);
        let (power, spare, other) = (q.clone(), q.clone(), q.clone());
        Ok(Chain { v, next, power, q, spare, other })
    }

    /// From k to 2k, or to 2k + 1 if the bit is set.
    fn step(&mut self, field: &Montgomery, scratch: &mut Scratch, bit: bool) -> Result<()> {
        let Chain { v, next, power, q, spare, other } = self;
        // V_(2k+1) = V_k V_(k+1) - P Q^k, which both steps need.
        field.mul(spare, v, next, scratch)?;
        field.sub(spare, power)?;
        if bit {
            // V_(2k+2) = V_(k+1)^2 - 2 Q^(k+1), and Q^(2k+1) = Q^k Q^(k+1).
            field.mul(other, power, q, scratch)?;
            field.mul(v, power, other, scratch)?;
            std::mem::swap(power, v);
            square_less_twice(field, scratch, next, other, v)?;
            std::mem::swap(v, spare);
        } else {
            // V_2k = V_k^2 - 2 Q^k, and Q^2k = (Q^k)^2.
            square_less_twice(field, scratch, v, power, other)?;
            std::mem::swap(next, spare);
            field.square(power, scratch)?;
        }
        Ok(())
    }

    /// From V_k and Q^k to V_2k and Q^2k, without V_(k+1).
    fn double(&mut self, field: &Montgomery, scratch: &mut Scratch) -> Result<()> {
        square_less_twice(field, scratch, &mut self.v, &self.power, &mut self.other)?;
        field.square(&mut self.power, scratch)
    }
}

/// `x = x^2 - 2 y`, with room for 2 y.
fn square_less_twice(
    field: &Montgomery,
    scratch: &mut Scratch,
    x: &mut [u64],
    y: &[u64],
    room: &mut [u64],
) -> Result<()> {
    field.square(x, scratch)?;
    room.copy_from_slice(y);
    field.add(room, y)?;
    field.sub(x, room)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::word::DIVISORS;
    use sorrel_base::Random;
    use sorrel_word::is_prime;

    const NONE: Limits = Limits::none();

    fn base_two(n: &Integer) -> bool {
        let none = Limits::none();
        let field = Montgomery::new(n, &none).unwrap();
        passes_base_two(&field, n, &mut field.scratch(), &none).unwrap()
    }

    fn lucas(n: &Integer) -> bool {
        let none = Limits::none();
        let field = Montgomery::new(n, &none).unwrap();
        passes_lucas(&field, n, &mut field.scratch(), &none).unwrap()
    }

    #[test]
    fn both_tests_agree_with_the_word_test() {
        // Numbers without factors below 2048, from the first composite one on.
        let first = 2053 * 2053;
        let mut random = Random::new(3);
        let random = (0..3000).map(|_| random.word() | (1 << 63) | 1);
        let numbers = (first..first + 300_000).step_by(2).chain(random);
        for n in numbers.filter(|&n| DIVISORS.iter().all(|d| !n.is_multiple_of(d.0))) {
            assert_eq!(passes_bpsw(&Integer::from(n), &NONE), Ok(is_prime(n)), "{n}");
        }
    }

    #[test]
    fn the_test_to_base_two_agrees_with_the_power() {
        let mut random = Random::new(4);
        for count in 1..40 {
            let n = Integer::from_digits(false, &random.digits(count % 20 + 1, count % 3)) * 2 + 1;
            let expected = n.is_one() || passes_base(&n, &Integer::from(2), &NONE).unwrap();
            assert!(n.is_one() || base_two(&n) == expected, "{n}");
        }
    }

    #[test]
    fn pseudoprimes_pass_one_test_but_not_the_other() {
        // Strong pseudoprimes to base 2, and strong Lucas pseudoprimes, as SymPy 1.14 says too.
        for n in [2047, 3277, 4033, 4681, 8321, 15841, 29341, 42799, 49141, 52633, 65281, 74665] {
            let n = Integer::from(n);
            assert!(base_two(&n) && passes_base(&n, &Integer::from(2), &NONE).unwrap(), "{n}");
            assert!(!lucas(&n), "{n}");
        }
        for n in [5459, 5777, 10877, 16109, 18971, 22499, 24569, 25199, 40309, 58519, 75077] {
            let n = Integer::from(n);
            assert!(!base_two(&n) && !passes_base(&n, &Integer::from(2), &NONE).unwrap(), "{n}");
            assert!(lucas(&n), "{n}");
        }
    }

    #[test]
    fn mersenne_and_fermat_numbers() {
        // Composite ones are strong pseudoprimes to base 2, and fail the Lucas test.
        let two = Integer::from(2);
        let composite = [67, 71, 73, 79, 83, 97, 101, 103, 109, 113, 131, 137, 139, 149];
        let fermat = [64, 128, 256].map(|k| two.power(k) + 1);
        for n in composite.map(|p| two.power(p) - 1).iter().chain(&fermat) {
            assert!(base_two(n) && !lucas(n), "{n}");
        }
        for p in [89, 107, 127, 521, 607, 1279] {
            let n = two.power(p) - 1;
            assert!(base_two(&n) && lucas(&n), "2^{p} - 1");
        }
    }
}
