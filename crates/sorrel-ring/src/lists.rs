//! Products of polynomials and of matrices that work over every ring.

use crate::Ring;
use sorrel_base::{Error, Limits, Result};

/// Below this many coefficients, Karatsuba's method costs more than it saves. Its products are cheap
/// compared to a product in a ring that has no version of its own.
const KARATSUBA: usize = 24;

/// The value of a polynomial at a point, by Horner's method.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_ring::{PrimeField, lists};
/// let field = PrimeField::new(7).unwrap();
/// assert_eq!(lists::value(&field, &[1, 0, 1], &2, &Limits::none()), Ok(5));
/// ```
pub fn value<R: Ring>(
    ring: &R,
    f: &[R::Element],
    at: &R::Element,
    limits: &Limits,
) -> Result<R::Element> {
    let mut sum = ring.zero();
    for block in f.rchunks(1024) {
        limits.check()?;
        for c in block.iter().rev() {
            let mut next = c.clone();
            ring.add_product(&mut next, &sum, at);
            sum = next;
        }
    }
    Ok(sum)
}

/// The product of two polynomials, see [`Ring::mul_polys`].
///
/// Karatsuba and Ofman, "Multiplication of many-digit numbers by automatic computers", 1962.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_ring::{PrimeField, lists};
/// let field = PrimeField::new(7).unwrap();
/// let product = lists::mul_polys(&field, &[1, 1], &[6, 1], &Limits::none());
/// assert_eq!(product, Ok(vec![6, 0, 1]));
/// ```
pub fn mul_polys<R: Ring>(
    ring: &R,
    a: &[R::Element],
    b: &[R::Element],
    limits: &Limits,
) -> Result<Vec<R::Element>> {
    let (long, short) = if a.len() < b.len() { (b, a) } else { (a, b) };
    if short.len() < KARATSUBA {
        return mul_polys_by_columns(ring, long, short, limits);
    }
    limits.check()?;
    let half = long.len().div_ceil(2);
    let (low, high) = long.split_at(half);
    let mut out = vec![ring.zero(); long.len() + short.len() - 1];
    if short.len() > half {
        karatsuba(ring, &mut out, [low, high], short.split_at(half).into(), limits)?;
    } else {
        add_lists(ring, &mut out, &mul_polys(ring, low, short, limits)?);
        add_lists(ring, &mut out[half..], &mul_polys(ring, high, short, limits)?);
    }
    Ok(out)
}

/// The quotient and the remainder, see [`Ring::div_polys`]. Each coefficient is a sum of products.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_ring::{ZZ, lists};
/// // x^2 + 5 = (x + 1) (x - 1) + 6
/// let [a, b] = [vec![5, 0, 1], vec![1, 1]].map(|x| x.into_iter().map(i64::into).collect::<Vec<_>>());
/// let [quotient, rest] = lists::div_polys(&ZZ, &a, &b, &1.into(), &Limits::none()).unwrap();
/// assert_eq!((quotient, rest), (vec![(-1).into(), 1.into()], vec![6.into()]));
/// ```
pub fn div_polys<R: Ring>(
    ring: &R,
    a: &[R::Element],
    b: &[R::Element],
    unit: &R::Element,
    limits: &Limits,
) -> Result<[Vec<R::Element>; 2]> {
    let size = b.len();
    let count = (a.len() + 1).saturating_sub(size);
    if count == 0 {
        return Ok([Vec::new(), a.to_vec()]);
    }
    // Kept backwards, so that each sum of products runs over two lists in the same direction.
    let mut quotient: Vec<R::Element> = Vec::with_capacity(count);
    for (i, x) in a.iter().rev().take(count).enumerate() {
        if i % 256 == 255 {
            limits.check()?;
        }
        let first = (i + 1).saturating_sub(size);
        let taken = ring.dot(&quotient[first..], &b[size - 1 + first - i..]);
        quotient.push(ring.mul(&ring.sub(x, &taken), unit));
    }
    let mut rest = Vec::with_capacity(size - 1);
    for (i, x) in a[..size - 1].iter().enumerate() {
        if i % 256 == 255 {
            limits.check()?;
        }
        let first = count.saturating_sub(i + 1);
        rest.push(ring.sub(x, &ring.dot(&quotient[first..], &b[first + i + 1 - count..])));
    }
    quotient.reverse();
    Ok([quotient, rest])
}

/// The product of two polynomials that are cut into a lower and an upper part at the same place. Three
/// products of parts are enough, because
/// (a + b x) (c + d x) = ac + ((a + b) (c + d) - ac - bd) x + bd x^2.
fn karatsuba<R: Ring>(
    ring: &R,
    out: &mut [R::Element],
    [a, b]: [&[R::Element]; 2],
    [c, d]: [&[R::Element]; 2],
    limits: &Limits,
) -> Result<()> {
    let sum = |low: &[R::Element], high: &[R::Element]| {
        let mut sum = low.to_vec();
        add_lists(ring, &mut sum, high);
        sum
    };
    let (lowest, highest) = (mul_polys(ring, a, c, limits)?, mul_polys(ring, b, d, limits)?);
    let mut middle = mul_polys(ring, &sum(a, b), &sum(c, d), limits)?;
    for part in [&lowest, &highest] {
        middle.iter_mut().zip(part).for_each(|(x, y)| *x = ring.sub(x, y));
    }
    add_lists(ring, out, &lowest);
    add_lists(ring, &mut out[a.len()..], &middle);
    add_lists(ring, &mut out[2 * a.len()..], &highest);
    Ok(())
}

/// `sum += list`, as far as both reach. What is beyond the end of `sum` has to be zero.
fn add_lists<R: Ring>(ring: &R, sum: &mut [R::Element], list: &[R::Element]) {
    sum.iter_mut().zip(list).for_each(|(sum, x)| ring.add_to(sum, x));
}

/// The product with one dot product for each coefficient, which is best for short ones.
pub fn mul_polys_by_columns<R: Ring>(
    ring: &R,
    a: &[R::Element],
    b: &[R::Element],
    limits: &Limits,
) -> Result<Vec<R::Element>> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let backwards: Vec<_> = b.iter().rev().cloned().collect();
    let mut out = Vec::with_capacity(a.len() + b.len() - 1);
    for place in 0..a.len() + b.len() - 1 {
        if place % 64 == 63 {
            limits.check()?;
        }
        let first = (place + 1).saturating_sub(b.len());
        let part = &a[first..a.len().min(place + 1)];
        out.push(ring.dot(part, &backwards[first + b.len() - 1 - place..]));
    }
    Ok(out)
}

/// An error unless both lists have as many entries as the shapes say.
pub fn check_shape<T>([rows, middle, columns]: [usize; 3], a: &[T], b: &[T]) -> Result<()> {
    if rows.checked_mul(middle) == Some(a.len()) && middle.checked_mul(columns) == Some(b.len()) {
        Ok(())
    } else {
        Err(Error::invalid("the matrices have more or fewer entries than their shapes say"))
    }
}

/// The columns of a matrix one after the other.
///
/// ```
/// use sorrel_ring::lists::transposed;
/// assert_eq!(transposed(3, &[1, 2, 3, 4, 5, 6]), [1, 4, 2, 5, 3, 6]);
/// ```
#[must_use]
pub fn transposed<T: Clone>(columns: usize, entries: &[T]) -> Vec<T> {
    let row = |i: usize| entries.iter().skip(i).step_by(columns.max(1)).cloned();
    (0..columns).flat_map(row).collect()
}

/// The product of two matrices with one dot product for each entry, see [`Ring::mul_matrices`].
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_ring::{PrimeField, lists};
/// let field = PrimeField::new(7).unwrap();
/// let product = lists::mul_matrices(&field, [1, 2, 1], &[3, 4], &[1, 2], &Limits::none());
/// assert_eq!(product, Ok(vec![4]));
/// ```
pub fn mul_matrices<R: Ring>(
    ring: &R,
    shape: [usize; 3],
    a: &[R::Element],
    b: &[R::Element],
    limits: &Limits,
) -> Result<Vec<R::Element>> {
    check_shape(shape, a, b)?;
    let [rows, middle, columns] = shape;
    if middle == 0 {
        return Ok(vec![ring.zero(); rows * columns]);
    }
    let turned = transposed(columns, b);
    let mut out = Vec::with_capacity(rows * columns);
    for row in a.chunks_exact(middle) {
        for column in turned.chunks_exact(middle) {
            limits.check()?;
            out.push(ring.dot(row, column));
        }
    }
    Ok(out)
}
