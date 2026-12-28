//! Reduction by the algorithm of Lenstra, Lenstra and Lovász, "Factoring polynomials with rational
//! coefficients", 1982. The work is done in doubles, every result is proven, and exact integers take
//! over when doubles fail.

use crate::float::most_bits;
use crate::proof::Interval;
use crate::{doubles, exact, proof};
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_matrix::{Matrices, Matrix};
use sorrel_ring::ZZ;

/// How strongly a basis is reduced.
///
/// Rows b_0, ..., b_(d-1) with the Gram-Schmidt vectors b*_i and b_i = b*_i + sum of mu_ij b*_j over
/// j < i are reduced if every |mu_ij| <= eta, and if
/// delta |b*_(i-1)|^2 <= |b*_i|^2 + mu_(i,i-1)^2 |b*_(i-1)|^2 for each i. The defaults are those of
/// FLINT, delta = 99/100 and eta = 51/100.
///
/// ```
/// use sorrel_int::Fraction;
/// use sorrel_lattice::Parameters;
/// let parameters = Parameters::new(Fraction::new(3, 4)?, Fraction::new(1, 2)?)?;
/// assert_eq!(parameters.delta(), &Fraction::new(3, 4)?);
/// assert!(Parameters::new(Fraction::new(1, 4)?, Fraction::new(1, 2)?).is_err());
/// # Ok::<(), sorrel_base::Error>(())
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parameters {
    delta: Fraction,
    eta: Fraction,
}

impl Parameters {
    /// Parameters with 1/4 < delta < 1 and 1/2 <= eta < sqrt(delta), for which a reduced basis is
    /// always found.
    pub fn new(delta: Fraction, eta: Fraction) -> Result<Parameters> {
        let quarter = Fraction::new(1, 4)?;
        if delta <= quarter || delta >= Fraction::ONE {
            return Err(Error::invalid("delta has to be between 1/4 and 1"));
        }
        if eta < Fraction::new(1, 2)? || eta.multiply(&eta, &Limits::none())? >= delta {
            return Err(Error::invalid("eta has to be at least 1/2 and below the root of delta"));
        }
        Ok(Parameters { delta, eta })
    }

    /// The factor in Lovász's condition.
    #[must_use]
    pub fn delta(&self) -> &Fraction {
        &self.delta
    }

    /// The bound of each |mu_ij|.
    #[must_use]
    pub fn eta(&self) -> &Fraction {
        &self.eta
    }
}

impl Default for Parameters {
    fn default() -> Parameters {
        let part = |n: i64| Fraction::from_reduced_parts(Integer::from(n), Integer::from(100));
        Parameters { delta: part(99), eta: part(51) }
    }
}

/// What is to be shown about rows without a zero row in front: the first `kept` of them are reduced,
/// and each later one has a squared Gram-Schmidt length above `bound`.
pub(crate) struct Claim<'a> {
    pub(crate) parameters: &'a Parameters,
    pub(crate) delta: Interval,
    pub(crate) eta: Interval,
    pub(crate) kept: usize,
    pub(crate) bound: &'a Integer,
}

impl<'a> Claim<'a> {
    pub(crate) fn new(parameters: &'a Parameters, kept: usize, bound: &'a Integer) -> Claim<'a> {
        let delta = Interval::around(parameters.delta.to_f64());
        let eta = Interval::around(parameters.eta.to_f64());
        Claim { parameters, delta, eta, kept, bound }
    }
}

/// Rows, and the transformation that makes them from the rows that were given, if it is wanted.
pub(crate) struct Basis {
    pub(crate) rows: Vec<Vec<Integer>>,
    pub(crate) transform: Option<Vec<Vec<Integer>>>,
}

impl Basis {
    fn new(a: &Matrix<Integer>, with_transform: bool) -> Basis {
        let rows = (0..a.rows()).map(|i| a.row(i).to_vec()).collect();
        let unit = |i: usize| (0..a.rows()).map(|j| Integer::from(i64::from(i == j))).collect();
        let transform = with_transform.then(|| (0..a.rows()).map(unit).collect());
        Basis { rows, transform }
    }

    /// Subtracts x times row j from row k, in the first `width` columns of the rows and in all of the
    /// transformation.
    pub(crate) fn subtract(&mut self, k: usize, j: usize, x: &Integer, width: usize) {
        subtract_row(&mut self.rows, k, j, x, width);
        if let Some(transform) = &mut self.transform {
            subtract_row(transform, k, j, x, usize::MAX);
        }
    }

    pub(crate) fn swap(&mut self, a: usize, b: usize) {
        self.rows.swap(a, b);
        if let Some(transform) = &mut self.transform {
            transform.swap(a, b);
        }
    }

    /// Moves row `from` to the place `to` before it, and the rows in between one place on.
    pub(crate) fn rotate(&mut self, to: usize, from: usize) {
        self.rows[to..=from].rotate_right(1);
        if let Some(transform) = &mut self.transform {
            transform[to..=from].rotate_right(1);
        }
    }

    /// Puts the zero rows first, in the order they had, and says how many there are.
    fn zeros_first(&mut self) -> usize {
        let is_zero = |row: &Vec<Integer>| row.iter().all(Integer::is_zero);
        let (zeros, others): (Vec<usize>, Vec<usize>) =
            (0..self.rows.len()).partition(|&i| is_zero(&self.rows[i]));
        let order: Vec<usize> = zeros.iter().chain(&others).copied().collect();
        let reorder = |rows: &mut Vec<Vec<Integer>>| {
            let mut old: Vec<_> = std::mem::take(rows).into_iter().map(Some).collect();
            *rows = order.iter().filter_map(|&i| old[i].take()).collect();
        };
        reorder(&mut self.rows);
        if let Some(transform) = &mut self.transform {
            reorder(transform);
        }
        zeros.len()
    }
}

/// rows[k] -= x * rows[j] in the first `width` columns, for j < k.
fn subtract_row(rows: &mut [Vec<Integer>], k: usize, j: usize, x: &Integer, width: usize) {
    let (head, tail) = rows.split_at_mut(k);
    let pairs = tail[0].iter_mut().zip(&head[j]).take(width);
    match x.to_i64() {
        Some(1) => pairs.for_each(|(a, b)| *a -= b),
        Some(-1) => pairs.for_each(|(a, b)| *a += b),
        _ => pairs.for_each(|(a, b)| a.subtract_product(x, b)),
    }
}

/// How many rows at the start are zero.
fn leading_zeros(rows: &[Vec<Integer>]) -> usize {
    rows.iter().take_while(|row| row.iter().all(Integer::is_zero)).count()
}

/// Whether the rows after their leading zero rows satisfy the claim, by the proof in doubles or else
/// with exact integers. `kept` counts the zero rows too.
fn is_proven(
    rows: &[Vec<Integer>],
    kept: usize,
    bound: &Integer,
    parameters: &Parameters,
    limits: &Limits,
) -> Result<bool> {
    let zeros = leading_zeros(rows);
    let claim = Claim::new(parameters, kept.saturating_sub(zeros), bound);
    match proof::decide(&rows[zeros..], &claim, limits)? {
        Some(truth) => Ok(truth),
        None => exact::is_reduced(&rows[zeros..], &claim, limits),
    }
}

/// Above so many bits, the leading bits of the entries are reduced first (as FLINT's
/// `fmpz_lll_with_removal_ulll` does).
const LEADING: i64 = 250;

fn most_bits_of(rows: &[Vec<Integer>]) -> i64 {
    rows.iter().map(|row| most_bits(row)).max().unwrap_or(0)
}

/// Reduces the leading bits of long entries, and does the same steps with the whole rows, as long as
/// that makes them shorter by a quarter of the bits that are kept.
fn reduce_leading_bits(basis: &mut Basis, parameters: &Parameters, limits: &Limits) -> Result<()> {
    let mut bits = most_bits_of(&basis.rows);
    while bits > LEADING {
        let steps = truncated_steps(&basis.rows, bits - LEADING, parameters, limits)?;
        if steps.entries().chunks(steps.columns().max(1)).enumerate().all(is_unit_row) {
            break;
        }
        basis.rows = product(&steps, &basis.rows, limits)?;
        if let Some(transform) = &basis.transform {
            basis.transform = Some(product(&steps, transform, limits)?);
        }
        let now = most_bits_of(&basis.rows);
        if now > bits - LEADING / 4 {
            break;
        }
        bits = now;
    }
    Ok(())
}

fn is_unit_row((i, row): (usize, &[Integer])) -> bool {
    row.iter().enumerate().all(|(j, x)| if i == j { x.is_one() } else { x.is_zero() })
}

/// The steps that reduce the rows with their last `shift` bits cut off: the left block of the reduced
/// rows of [I | rows / 2^shift]. A failure in doubles still leaves unimodular steps.
fn truncated_steps(
    rows: &[Vec<Integer>],
    shift: i64,
    parameters: &Parameters,
    limits: &Limits,
) -> Result<Matrix<Integer>> {
    let d = rows.len();
    let unit = |i: usize| (0..d).map(move |j| Integer::from(i64::from(i == j)));
    let cut = |row: &Vec<Integer>| row.iter().map(|x| x >> shift as usize).collect::<Vec<_>>();
    let truncated =
        rows.iter().enumerate().map(|(i, row)| unit(i).chain(cut(row)).collect::<Vec<_>>());
    let mut basis = Basis { rows: truncated.collect(), transform: None };
    doubles::reduce(&mut basis, parameters, None, limits)?;
    let entries = basis.rows.into_iter().flat_map(|row| row.into_iter().take(d)).collect();
    Matrix::new(d, d, entries)
}

fn product(
    a: &Matrix<Integer>,
    rows: &[Vec<Integer>],
    limits: &Limits,
) -> Result<Vec<Vec<Integer>>> {
    let b = Matrix::from_rows(rows.to_vec())?;
    let c = Matrices::new(ZZ).multiply(a, &b, limits)?;
    Ok((0..c.rows()).map(|i| c.row(i).to_vec()).collect())
}

/// Reduces the rows, and says how many of them are kept. The result is proven.
fn reduce(
    a: &Matrix<Integer>,
    with_transform: bool,
    bound: Option<&Integer>,
    parameters: &Parameters,
    limits: &Limits,
) -> Result<(Basis, usize)> {
    let mut basis = Basis::new(a, with_transform);
    let zero = Integer::ZERO;
    let claimed = bound.unwrap_or(&zero);
    reduce_leading_bits(&mut basis, parameters, limits)?;
    if let Some(kept) = doubles::reduce(&mut basis, parameters, bound, limits)?
        && is_proven(&basis.rows, kept, claimed, parameters, limits)?
    {
        return Ok((basis, kept));
    }
    let kept = reduce_exactly(&mut basis, parameters, bound, limits)?;
    if is_proven(&basis.rows, kept, claimed, parameters, limits)? {
        return Ok((basis, kept));
    }
    Err(Error::unsupported(
        "a reduced basis, because the exact reduction found none, which is a fault",
    ))
}

/// Reduces with exact integers, after the zero rows are put first.
fn reduce_exactly(
    basis: &mut Basis,
    parameters: &Parameters,
    bound: Option<&Integer>,
    limits: &Limits,
) -> Result<usize> {
    let zeros = basis.zeros_first();
    let rows = basis.rows.split_off(zeros);
    let transform = basis.transform.as_mut().map(|transform| transform.split_off(zeros));
    let mut others = Basis { rows, transform };
    let kept = exact::reduce(&mut others, &parameters.delta, bound, limits)?;
    basis.rows.append(&mut others.rows);
    if let (Some(transform), Some(more)) = (&mut basis.transform, &mut others.transform) {
        transform.append(more);
    }
    Ok(zeros + kept)
}

fn matrix(rows: Vec<Vec<Integer>>, columns: usize) -> Result<Matrix<Integer>> {
    let count = rows.len();
    Matrix::new(count, columns, rows.into_iter().flatten().collect())
}

/// A reduced basis of the lattice spanned by the rows. If the rows depend on each other, zero rows
/// come first, one for each row too many. The result is proven to be reduced.
///
/// The work is done in doubles (Nguyen and Stehlé, "An LLL algorithm with quadratic complexity",
/// 2009), and long entries are first reduced by their leading bits. A proof checks the result, and
/// exact integers take over if it fails.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_lattice::{Parameters, is_reduced, lll};
/// use sorrel_matrix::Matrix;
/// let a = Matrix::new(2, 2, [1, 0, 100, 1].map(Integer::from).to_vec())?;
/// let b = lll(&a, &Parameters::default(), &Limits::none())?;
/// assert_eq!(b.entries(), [1, 0, 0, 1].map(Integer::from));
/// assert!(is_reduced(&b, &Parameters::default(), &Limits::none())?);
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn lll(
    a: &Matrix<Integer>,
    parameters: &Parameters,
    limits: &Limits,
) -> Result<Matrix<Integer>> {
    let (basis, _) = reduce(a, false, None, parameters, limits)?;
    matrix(basis.rows, a.columns())
}

/// A reduced basis as [`lll`] finds it, and the unimodular matrix U with U * a = basis.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_lattice::{Parameters, lll_transform};
/// use sorrel_matrix::{Matrices, Matrix};
/// use sorrel_ring::ZZ;
/// let a = Matrix::new(2, 3, [1, 2, 3, 4, 5, 6].map(Integer::from).to_vec())?;
/// let (b, u) = lll_transform(&a, &Parameters::default(), &Limits::none())?;
/// let matrices = Matrices::new(ZZ);
/// assert_eq!(matrices.multiply(&u, &a, &Limits::none())?, b);
/// assert_eq!(matrices.determinant(&u, &Limits::none())?.abs(), Integer::ONE);
/// assert_eq!(Integer::dot(b.row(0), b.row(0)), Integer::from(5));
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn lll_transform(
    a: &Matrix<Integer>,
    parameters: &Parameters,
    limits: &Limits,
) -> Result<(Matrix<Integer>, Matrix<Integer>)> {
    let (basis, _) = reduce(a, true, None, parameters, limits)?;
    let transform = basis.transform.unwrap_or_default();
    Ok((matrix(basis.rows, a.columns())?, matrix(transform, a.rows())?))
}

/// A reduced basis without the rows at the end whose Gram-Schmidt vector is long: all rows, and how
/// many of them are kept. Each row after the kept ones has a squared Gram-Schmidt length above
/// `bound`, so every vector of the lattice whose squared length is at most `bound` is a combination
/// of the kept rows. The kept rows are reduced, and zero rows first count as kept. The bound is
/// that of FLINT's `fmpz_lll_with_removal`, which is used to factor polynomials.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_lattice::{Parameters, lll_with_removal};
/// use sorrel_matrix::Matrix;
/// let a = Matrix::new(2, 2, [1, 0, 0, 100].map(Integer::from).to_vec())?;
/// let (b, kept) = lll_with_removal(&a, &Integer::from(50), &Parameters::default(), &Limits::none())?;
/// assert_eq!((b.row(0), kept), ([1, 0].map(Integer::from).as_slice(), 1));
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn lll_with_removal(
    a: &Matrix<Integer>,
    bound: &Integer,
    parameters: &Parameters,
    limits: &Limits,
) -> Result<(Matrix<Integer>, usize)> {
    let (basis, kept) = reduce(a, false, Some(bound), parameters, limits)?;
    Ok((matrix(basis.rows, a.columns())?, kept))
}

/// Whether the rows are reduced: after the zero rows at the start, they have to be independent and
/// satisfy the conditions of [`Parameters`]. The answer is proven, in doubles with bounds of their
/// errors where that decides it (Villard, "Certification of the QR factor R, and of lattice basis
/// reducedness", 2007), and with exact integers otherwise.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_lattice::{Parameters, is_reduced};
/// use sorrel_matrix::Matrix;
/// let a = Matrix::new(2, 2, [1, 0, 3, 1].map(Integer::from).to_vec())?;
/// assert!(!is_reduced(&a, &Parameters::default(), &Limits::none())?);
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn is_reduced(a: &Matrix<Integer>, parameters: &Parameters, limits: &Limits) -> Result<bool> {
    let rows: Vec<Vec<Integer>> = (0..a.rows()).map(|i| a.row(i).to_vec()).collect();
    is_proven(&rows, rows.len(), &Integer::ZERO, parameters, limits)
}

/// Whether the first `kept` rows are reduced as [`is_reduced`] says, and each later row has a squared
/// Gram-Schmidt length above `bound`. Zero rows at the start count as kept.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_int::Integer;
/// use sorrel_lattice::{Parameters, is_reduced_with_removal};
/// use sorrel_matrix::Matrix;
/// let a = Matrix::new(2, 2, [1, 0, 0, 100].map(Integer::from).to_vec())?;
/// let check = |kept, bound: i64| {
///     is_reduced_with_removal(&a, &Integer::from(bound), kept, &Parameters::default(), &Limits::none())
/// };
/// assert!(check(1, 9999)? && !check(1, 10000)? && check(2, 0)?);
/// # Ok::<(), sorrel_base::Error>(())
/// ```
pub fn is_reduced_with_removal(
    a: &Matrix<Integer>,
    bound: &Integer,
    kept: usize,
    parameters: &Parameters,
    limits: &Limits,
) -> Result<bool> {
    let rows: Vec<Vec<Integer>> = (0..a.rows()).map(|i| a.row(i).to_vec()).collect();
    is_proven(&rows, kept, bound, parameters, limits)
}
