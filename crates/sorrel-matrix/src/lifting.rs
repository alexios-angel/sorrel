//! Systems of linear equations with integers.
//!
//! The solution is found digit by digit in base p, for a prime p. Each digit costs only two products of
//! a matrix and a list, because the inverse modulo p stays the same. Then Euclid's algorithm finds the
//! fractions (Dixon, "Exact solution of linear equations using p-adic expansions", Numerische Mathematik
//! 40, 1982).

use crate::{Matrix, elimination};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::{PrimeField, Ring};

/// A square matrix of integers, prepared for equations with it.
pub(crate) struct Lifting<'a> {
    a: &'a Matrix<Integer>,
    field: PrimeField,
    /// The inverse of the matrix modulo p.
    inverse: Matrix<u64>,
    /// The determinant modulo p.
    determinant: u64,
    /// The determinant is not larger than this.
    bound: Integer,
}

/// Numerators over one denominator.
type Fractions = (Vec<Integer>, Integer);

/// A whole number that is larger than the length of a list as a vector.
pub(crate) fn length(list: &[Integer], limits: &Limits) -> Result<Integer> {
    Ok(Integer::dot(list, list).sqrt_rem(limits)?.0 + 1)
}

/// The product of the lengths of all columns. No determinant is larger (Hadamard, 1893).
pub(crate) fn hadamard(a: &Matrix<Integer>, limits: &Limits) -> Result<Integer> {
    let turned = a.transposed();
    let lengths = (0..a.columns()).map(|j| length(turned.row(j), limits));
    lengths.into_iter().try_fold(Integer::ONE, |product, length| Ok(product * length?))
}

/// A list of numbers in base p, the lowest digit of all of them first.
struct Digits {
    digits: Vec<Vec<u64>>,
    /// p to the number of digits.
    modulus: Integer,
    /// p, p^2, p^4 and so on.
    powers: Vec<Integer>,
}

impl Digits {
    fn new(p: Integer) -> Digits {
        Digits { digits: Vec::new(), modulus: Integer::ONE, powers: vec![p] }
    }

    fn push(&mut self, digit: Vec<u64>) {
        self.digits.push(digit);
        self.modulus *= &self.powers[0];
        if self.digits.len() > 1 << self.powers.len() {
            let last = &self.powers[self.powers.len() - 1];
            let square = last * last;
            self.powers.push(square);
        }
    }

    /// One of the numbers.
    fn number(&self, i: usize) -> Integer {
        let mut parts: Vec<Integer> = self.digits.iter().map(|x| Integer::from(x[i])).collect();
        for power in &self.powers {
            let join = |pair: &[Integer]| match pair {
                [low, high] => low + high * power,
                _ => pair[0].clone(),
            };
            parts = parts.chunks(2).map(join).collect();
        }
        parts.pop().unwrap_or(Integer::ZERO)
    }

    /// The fractions whose remainders these are, with numerators up to `most[0]` and a common denominator
    /// up to `most[1]`. Nothing if there are none.
    fn fractions(&self, most: [&Integer; 2], limits: &Limits) -> Result<Option<Fractions>> {
        let mut common = Integer::ONE;
        let mut found: Vec<(Fraction, Integer)> = Vec::new();
        for i in 0..self.digits.first().map_or(0, Vec::len) {
            limits.check()?;
            // Most of them have the same denominator, so that this is whole from the second one on.
            let scaled = self.number(i) * &common;
            let left = most[1].div_rem(&common)?.0;
            let Some(x) = scaled.fraction_mod(&self.modulus, [most[0], &left], limits)? else {
                return Ok(None);
            };
            common *= x.denominator();
            found.push((x, common.clone()));
        }
        let numerators = found.iter().map(|(x, then)| x.numerator() * common.exact_quotient(then));
        Ok(Some((numerators.collect(), common.clone())))
    }
}

impl<'a> Lifting<'a> {
    /// Prepares a matrix, or gives nothing if its determinant is 0 modulo p.
    pub(crate) fn new(
        a: &'a Matrix<Integer>,
        field: PrimeField,
        limits: &Limits,
    ) -> Result<Option<Lifting<'a>>> {
        let reduced = a.map(|x| field.integer(x));
        let Some((inverse, determinant)) =
            elimination::inverse_and_determinant(&field, &reduced, limits)?
        else {
            return Ok(None);
        };
        let bound = hadamard(a, limits)?;
        Ok(Some(Lifting { a, field, inverse, determinant, bound }))
    }

    /// The field with p elements, and the determinant in it.
    pub(crate) fn determinant(&self) -> (PrimeField, u64) {
        (self.field, self.determinant)
    }

    /// The determinant is not larger than this.
    pub(crate) fn bound(&self) -> &Integer {
        &self.bound
    }

    /// The x with a * x = b, as numerators over one denominator.
    pub(crate) fn solve(
        &self,
        b: &Matrix<Integer>,
        limits: &Limits,
    ) -> Result<(Matrix<Integer>, Integer)> {
        let columns = b.transposed();
        let solve = |j: usize| self.solve_one(columns.row(j), limits);
        let solutions = (0..b.columns()).map(solve).collect::<Result<Vec<_>>>()?;
        let common = solutions.iter().fold(Integer::ONE, |common, (_, below)| common.lcm(below));
        let entries = solutions.iter().flat_map(|(above, below)| {
            let factor = common.exact_quotient(below);
            above.iter().map(move |x| x * &factor)
        });
        let turned = Matrix::new(b.columns(), b.rows(), entries.collect())?;
        Ok((turned.transposed(), common))
    }

    /// The same for one column.
    pub(crate) fn solve_one(&self, b: &[Integer], limits: &Limits) -> Result<Fractions> {
        // By Cramer's rule, each numerator is a determinant with b as one of its columns.
        let most = [&(&self.bound * length(b, limits)?), &self.bound];
        let enough = most[0] * most[1] * 2;
        let p = self.field.characteristic();
        let mut known = Digits::new(p.clone());
        let mut rest = b.to_vec();
        loop {
            limits.check()?;
            let digit = self.digit(&rest);
            self.subtract(&mut rest, &digit, &p);
            known.push(digit);
            if known.modulus > enough {
                let answer = known.fractions(most, limits)?;
                return answer.ok_or(Error::invalid("the bound for these equations is wrong"));
            }
            if known.digits.len().is_power_of_two()
                && let Some(answer) = self.short_solution(&known, b, limits)?
            {
                return Ok(answer);
            }
        }
    }

    /// The solution, if it is much shorter than the largest that could be. A guess is tried out, because
    /// so few digits prove nothing.
    fn short_solution(
        &self,
        known: &Digits,
        b: &[Integer],
        limits: &Limits,
    ) -> Result<Option<Fractions>> {
        // The digits have to say 64 bits more than the fraction, or most guesses would be nonsense.
        let most = (&known.modulus >> 64).sqrt_rem(limits)?.0;
        let guess = known.fractions([&most, &most], limits)?;
        let is_right = |(above, below): &Fractions| {
            let is_equal = |i: usize| Integer::dot(self.a.row(i), above) == &b[i] * below;
            (0..b.len()).all(is_equal)
        };
        Ok(guess.filter(is_right))
    }

    /// The solution modulo p.
    fn digit(&self, b: &[Integer]) -> Vec<u64> {
        let b: Vec<u64> = b.iter().map(|x| self.field.integer(x)).collect();
        (0..b.len()).map(|i| self.field.dot(self.inverse.row(i), &b)).collect()
    }

    /// Takes a digit times the matrix from the right side, which can be divided by p then.
    fn subtract(&self, rest: &mut [Integer], digit: &[u64], p: &Integer) {
        let digit: Vec<Integer> = digit.iter().map(|&x| Integer::from(x)).collect();
        for (i, rest) in rest.iter_mut().enumerate() {
            *rest = (&*rest - Integer::dot(self.a.row(i), &digit)).exact_quotient(p);
        }
    }
}
