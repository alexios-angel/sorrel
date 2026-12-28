//! Products of polynomials and matrices with fractions as entries. They are products of integers after
//! the denominators have been taken out.

use crate::integer_lists;
use crate::lists::check_shape;
use sorrel_base::{Limits, Result};
use sorrel_int::{Fraction, Integer};

/// Numerators over one common denominator, which is the smallest possible one.
///
/// ```
/// use sorrel_int::{Fraction, Integer};
/// use sorrel_ring::common_denominator;
/// let list = [Fraction::new(1, 2).unwrap(), Fraction::new(1, 3).unwrap()];
/// let (numerators, denominator) = common_denominator(&list);
/// assert_eq!(numerators, [Integer::from(3), Integer::from(2)]);
/// assert_eq!(denominator, Integer::from(6));
/// ```
#[must_use]
pub fn common_denominator(list: &[Fraction]) -> (Vec<Integer>, Integer) {
    let mut common = Integer::ONE;
    for x in list {
        if common != *x.denominator() {
            common = common.lcm(x.denominator());
        }
    }
    let numerator = |x: &Fraction| match x.is_zero() || common == *x.denominator() {
        true => x.numerator().clone(),
        false => x.numerator() * common.exact_quotient(x.denominator()),
    };
    (list.iter().map(numerator).collect(), common)
}

/// The fraction with this numerator and a denominator that is known to be above zero.
fn over(numerator: Integer, denominator: &Integer) -> Fraction {
    let common = numerator.gcd(denominator);
    let divided = |x: Integer| if common.is_one() { x } else { x.exact_quotient(&common) };
    Fraction::from_reduced_parts(divided(numerator), divided(denominator.clone()))
}

pub(crate) fn mul_polys(a: &[Fraction], b: &[Fraction], limits: &Limits) -> Result<Vec<Fraction>> {
    let ((a, below_a), (b, below_b)) = (common_denominator(a), common_denominator(b));
    let below = below_a * below_b;
    let product = integer_lists::mul_polys(&a, &b, limits)?;
    Ok(product.into_iter().map(|x| over(x, &below)).collect())
}

/// The values of a polynomial. Only the last step for each point has to reduce a fraction.
pub(crate) fn values(
    f: &[Fraction],
    points: &[Fraction],
    limits: &Limits,
) -> Result<Vec<Fraction>> {
    let (f, below) = common_denominator(f);
    let value = |x: &Fraction| {
        let (sum, power) = integer_lists::value(&f, [x.numerator(), x.denominator()], limits)?;
        Ok(over(sum, &(&below * power)))
    };
    points.iter().map(value).collect()
}

/// Each row of `a` and each column of `b` gets a denominator of its own, which keeps the numbers short.
pub(crate) fn mul_matrices(
    shape: [usize; 3],
    a: &[Fraction],
    b: &[Fraction],
    limits: &Limits,
) -> Result<Vec<Fraction>> {
    check_shape(shape, a, b)?;
    let [rows, middle, columns] = shape;
    if middle == 0 || columns == 0 {
        return Ok(vec![Fraction::ZERO; rows * columns]);
    }
    let mut below = [Vec::new(), Vec::new()];
    let whole = |lines: std::slice::ChunksExact<'_, Fraction>, below: &mut Vec<Integer>| {
        lines
            .flat_map(|line| {
                let (line, denominator) = common_denominator(line);
                below.push(denominator);
                line
            })
            .collect::<Vec<Integer>>()
    };
    let turned = crate::lists::transposed(columns, b);
    let a = whole(a.chunks_exact(middle), &mut below[0]);
    let b = whole(turned.chunks_exact(middle), &mut below[1]);
    let b = crate::lists::transposed(middle, &b);
    let product = integer_lists::mul_matrices(shape, &a, &b, limits)?;
    let entry = |(i, x)| over(x, &(&below[0][i / columns] * &below[1][i % columns]));
    Ok(product.into_iter().enumerate().map(entry).collect())
}
