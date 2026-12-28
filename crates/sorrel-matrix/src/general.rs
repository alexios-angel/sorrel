//! Algorithms that only add and multiply, so that they work over every commutative ring.

use crate::{Matrices, Matrix};
use sorrel_base::{Error, Limits, Result};
use sorrel_ring::{Domain, Ring};

/// The determinant of a matrix with at most three rows, by its definition.
pub(crate) fn small_determinant<R: Ring>(ring: &R, a: &Matrix<R::Element>) -> R::Element {
    // The determinant of two columns of the last two rows.
    let minor = |i: usize, j: usize| {
        let [upper, lower] = [2, 1].map(|k| a.row(a.rows() - k));
        ring.sub(&ring.mul(&upper[i], &lower[j]), &ring.mul(&upper[j], &lower[i]))
    };
    match a.rows() {
        0 => ring.one(),
        1 => a.row(0)[0].clone(),
        2 => minor(0, 1),
        _ => {
            // The order of the columns takes care of the signs.
            let mut sum = ring.mul(&a.row(0)[0], &minor(1, 2));
            ring.add_product(&mut sum, &a.row(0)[1], &minor(2, 0));
            ring.add_product(&mut sum, &a.row(0)[2], &minor(0, 1));
            sum
        }
    }
}

/// The characteristic polynomial from the constant coefficient on.
///
/// The one of the first k + 1 rows and columns follows from the one of the first k (Berkowitz, "On
/// computing the determinant in small parallel time using a small number of processors", Information
/// Processing Letters 18, 1984).
pub(crate) fn charpoly<R: Ring>(
    ring: &R,
    a: &Matrix<R::Element>,
    limits: &Limits,
) -> Result<Vec<R::Element>> {
    // The highest coefficient comes first here.
    let mut poly = vec![ring.one()];
    for k in 0..a.rows() {
        let row = &a.row(k)[..k];
        let mut column: Vec<_> = (0..k).map(|i| a.row(i)[k].clone()).collect();
        let mut factor = vec![ring.one(), ring.negate(&a.row(k)[k])];
        for _ in 0..k {
            limits.check()?;
            factor.push(ring.negate(&ring.dot(row, &column)));
            column = (0..k).map(|i| ring.dot(&a.row(i)[..k], &column)).collect();
        }
        poly = ring.mul_polys(&factor, &poly, limits)?;
        poly.truncate(k + 2);
    }
    poly.reverse();
    Ok(poly)
}

/// The adjugate matrix from the characteristic polynomial, because every matrix is a root of its own
/// one (Cayley and Hamilton).
pub(crate) fn adjugate<R: Ring>(
    matrices: &Matrices<R>,
    a: &Matrix<R::Element>,
    charpoly: &[R::Element],
    limits: &Limits,
) -> Result<Matrix<R::Element>> {
    let size = a.rows();
    let mut sum = matrices.identity(size)?;
    for coefficient in charpoly.iter().take(size).skip(1).rev() {
        let diagonal = matrices.scalar(size, coefficient)?;
        sum = matrices.add(&matrices.multiply(&sum, a, limits)?, &diagonal)?;
    }
    Ok(if size % 2 == 1 { sum } else { matrices.negate(&sum) })
}

/// The inverse, which exists exactly when the determinant has one.
pub(crate) fn inverse<R: Ring>(
    matrices: &Matrices<R>,
    a: &Matrix<R::Element>,
    limits: &Limits,
) -> Result<Matrix<R::Element>> {
    let ring = matrices.base();
    let charpoly = charpoly(ring, a, limits)?;
    let sign = if a.rows().is_multiple_of(2) { ring.one() } else { ring.negate(&ring.one()) };
    let no_inverse = |_| Error::NotInvertible("the matrix has no inverse".into());
    let factor = ring.inverse(&ring.mul(&sign, &charpoly[0])).map_err(no_inverse)?;
    Ok(matrices.scale(&adjugate(matrices, a, &charpoly, limits)?, &factor))
}

/// The determinant by elimination in which every division leaves no remainder (Bareiss, "Sylvester's
/// identity and multistep integer-preserving Gaussian elimination", Mathematics of Computation 22, 1968).
pub(crate) fn exact_determinant<R: Domain>(
    ring: &R,
    a: &Matrix<R::Element>,
    limits: &Limits,
) -> Result<R::Element> {
    let size = a.rows();
    let mut rows: Vec<Vec<R::Element>> = (0..size).map(|i| a.row(i).to_vec()).collect();
    let mut last = ring.one();
    let mut is_odd = false;
    for k in 0..size {
        limits.check()?;
        let Some(place) = rows.iter().position(|row| !ring.is_zero(&row[k])) else {
            return Ok(ring.zero());
        };
        // Moving a row up past `place` others changes the sign so many times.
        let pivot = rows.remove(place);
        is_odd ^= place % 2 == 1;
        for row in &mut rows {
            exact_step(ring, &mut row[k..], &pivot[k..], &last)?;
        }
        last = pivot[k].clone();
    }
    Ok(if is_odd { ring.negate(&last) } else { last })
}

/// Makes the first entry of a row zero, and divides the others by the last pivot. The zero isn't written.
fn exact_step<R: Domain>(
    ring: &R,
    row: &mut [R::Element],
    pivot: &[R::Element],
    last: &R::Element,
) -> Result<()> {
    let (first, row) = row.split_at_mut(1);
    let minus = ring.negate(&first[0]);
    for (x, y) in row.iter_mut().zip(&pivot[1..]) {
        *x = ring.mul(x, &pivot[0]);
        ring.add_product(x, &minus, y);
        *x = ring.divide(x, last)?;
    }
    Ok(())
}
