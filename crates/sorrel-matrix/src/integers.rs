//! Matrices of integers. Most of the work is done modulo primes, where all numbers stay short.

use crate::elimination::Elimination;
use crate::entries::{Echelon, no_inverse};
use crate::lifting::{Lifting, hadamard, length};
use crate::matrices::others;
use crate::{Matrices, Matrix, elimination, general};
use sorrel_base::{Error, Limits, Random, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_ring::{PrimeField, QQ, Remainders, Ring, ZZ, word_primes};

/// Below this many rows, elimination with the integers themselves is faster.
const FEW: usize = 12;

fn modulo(field: &PrimeField, a: &Matrix<Integer>) -> Matrix<u64> {
    a.map(|x| field.integer(x))
}

/// The determinant.
///
/// The solution of equations with a random right side has a denominator that divides the determinant, and
/// little is missing from it. The rest is found modulo primes (Abbott, Bronstein and Mulders, "Fast
/// deterministic computation of determinants of dense matrices", 1999).
pub(crate) fn determinant(a: &Matrix<Integer>, limits: &Limits) -> Result<Integer> {
    if a.rows() < FEW {
        return general::exact_determinant(&ZZ, a, limits);
    }
    let bound = hadamard(a, limits)?;
    let mut primes = word_primes();
    let mut divides = Integer::ONE;
    // A determinant that is 0 modulo so many primes is 0.
    while divides <= bound {
        let Some(field) = primes.next() else { break };
        divides *= field.characteristic();
        if let Some(lifting) = Lifting::new(a, field, limits)? {
            return determinant_by_divisor(&lifting, a, primes, limits);
        }
    }
    Ok(Integer::ZERO)
}

fn determinant_by_divisor(
    lifting: &Lifting<'_>,
    a: &Matrix<Integer>,
    primes: impl Iterator<Item = PrimeField>,
    limits: &Limits,
) -> Result<Integer> {
    let mut random = Random::new(a.rows() as u64);
    let right: Vec<_> = (0..a.rows()).map(|_| Integer::from(random.below(1 << 16)) + 1).collect();
    let divisor = lifting.solve_one(&right, limits)?.1;
    let bound = lifting.bound().div_rem(&divisor)?.0 * 2;
    let mut factor = Remainders::new(1);
    let others = primes.map(|field| {
        let determinant = elimination::determinant(&field, modulo(&field, a), limits)?;
        Ok((field, determinant))
    });
    for known in std::iter::once(Ok(lifting.determinant())).chain(others) {
        let (field, determinant) = known?;
        // A prime that divides the divisor says nothing.
        let Ok(quotient) = field.divide(&determinant, &field.integer(&divisor)) else { continue };
        factor.add(&field, &[quotient]);
        if *factor.modulus() > bound {
            return Ok(factor.numbers().swap_remove(0) * divisor);
        }
    }
    Err(Error::unsupported("a determinant that needs more primes than there are"))
}

/// The characteristic polynomial from the constant coefficient on.
pub(crate) fn charpoly(a: &Matrix<Integer>, limits: &Limits) -> Result<Vec<Integer>> {
    // Each coefficient is a sum of determinants of some rows and columns. All of these sums together
    // are not above the product of 1 + length over all rows, by Hadamard's bound for each.
    let mut bound = Integer::from(2);
    for i in 0..a.rows() {
        bound *= length(a.row(i), limits)? + 1;
    }
    let mut known = Remainders::new(a.rows() + 1);
    for field in word_primes() {
        known.add(&field, &elimination::charpoly(&field, &modulo(&field, a), limits)?);
        if *known.modulus() > bound {
            break;
        }
    }
    Ok(known.numbers())
}

/// The inverse, if it has only integers.
pub(crate) fn inverse(a: &Matrix<Integer>, limits: &Limits) -> Result<Matrix<Integer>> {
    let identity = Matrices::new(ZZ).identity(a.rows())?;
    let (above, below) = solve(a, &identity, limits).map_err(no_inverse)?;
    if below.is_one() {
        Ok(above)
    } else {
        Err(Error::NotInvertible("the inverse of the matrix needs fractions".into()))
    }
}

/// The number of independent rows.
pub(crate) fn rank(a: &Matrix<Integer>, limits: &Limits) -> Result<usize> {
    let Some(field) = word_primes().next() else { return Ok(0) };
    let mut elimination = Elimination::new(&field, modulo(&field, a), limits);
    elimination.reduce(0..a.columns())?;
    // Modulo a prime the rank can only be too small.
    match elimination.pivots().len() {
        rank if rank == a.rows().min(a.columns()) => Ok(rank),
        _ => Ok(echelon(a, limits)?.pivots.len()),
    }
}

/// The only x with a * x = b, as numerators over one denominator.
pub(crate) fn solve(
    a: &Matrix<Integer>,
    b: &Matrix<Integer>,
    limits: &Limits,
) -> Result<(Matrix<Integer>, Integer)> {
    if a.is_square()
        && let Some(field) = word_primes().next()
        && let Some(lifting) = Lifting::new(a, field, limits)?
    {
        return lifting.solve(b, limits);
    }
    // The echelon form of both together has the solution beside the identity.
    let size = a.columns();
    let Reduced { above, below, pivots, .. } = reduce(&a.beside(b)?, limits)?;
    if pivots.last().is_some_and(|&last| last >= size) {
        return Err(elimination::no_solution());
    }
    if pivots.len() < size {
        return Err(elimination::many_solutions());
    }
    Ok((above, below))
}

/// The echelon form of a matrix, without what is obvious.
struct Reduced {
    /// The columns of the pivots, and the others.
    pivots: Vec<usize>,
    free: Vec<usize>,
    /// The entries in the rows with a pivot and the columns without one, over one denominator.
    above: Matrix<Integer>,
    below: Integer,
}

/// Finds the pivots modulo a prime, solves equations for the other columns, and checks all of it.
fn reduce(a: &Matrix<Integer>, limits: &Limits) -> Result<Reduced> {
    for field in word_primes() {
        let mut elimination = Elimination::new(&field, modulo(&field, a), limits);
        elimination.reduce(0..a.columns())?;
        let pivots = elimination.pivots().to_vec();
        let free: Vec<usize> = others(a.columns(), &pivots).collect();
        let rows = elimination.pivot_rows();
        let basis = a.select(rows, &pivots)?;
        let Some(lifting) = Lifting::new(&basis, field, limits)? else { continue };
        let (above, below) = lifting.solve(&a.select(rows, &free)?, limits)?;
        let reduced = Reduced { pivots, free, above, below };
        if reduced.is_right_for(a, limits)? {
            return Ok(reduced);
        }
    }
    Err(Error::unsupported("a matrix that needs more primes than there are"))
}

impl Reduced {
    /// The pivots modulo p are right if every row of the matrix is a sum of multiples of these rows, and
    /// if they have the form of steps. That there are not too many of them was seen modulo p.
    fn is_right_for(&self, a: &Matrix<Integer>, limits: &Limits) -> Result<bool> {
        let is_step = |(i, x): (usize, &Integer)| {
            let (row, column) = (i / self.free.len(), i % self.free.len());
            x.is_zero() || self.pivots[row] < self.free[column]
        };
        if !self.above.entries().iter().enumerate().all(is_step) {
            return Ok(false);
        }
        let rows: Vec<usize> = (0..a.rows()).collect();
        let matrices = Matrices::new(ZZ);
        let sums = matrices.multiply(&a.select(&rows, &self.pivots)?, &self.above, limits)?;
        Ok(sums == matrices.scale(&a.select(&rows, &self.free)?, &self.below))
    }
}

/// The reduced echelon form over the fractions.
pub(crate) fn echelon(a: &Matrix<Integer>, limits: &Limits) -> Result<Echelon<Fraction>> {
    let Reduced { pivots, free, above, below } = reduce(a, limits)?;
    let mut entries = Matrices::new(QQ).zero(a.rows(), a.columns())?.into_entries();
    for (row, pivot) in pivots.iter().enumerate() {
        let out = &mut entries[row * a.columns()..];
        out[*pivot] = Fraction::ONE;
        for (&column, x) in free.iter().zip(above.row(row)) {
            out[column] = Fraction::new(x.clone(), below.clone())?;
        }
    }
    Ok(Echelon { matrix: Matrix::new(a.rows(), a.columns(), entries)?, pivots })
}
