//! Arithmetic with matrices.

use crate::entries::{Echelon, Entries};
use crate::{Matrix, general};
use sorrel_base::{Error, Limits, Result, Stop};
use sorrel_ring::Ring;

/// Computes with the matrices over one ring.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_matrix::{Matrices, Matrix};
/// use sorrel_ring::PrimeField;
/// let ring = Matrices::new(PrimeField::new(7).unwrap());
/// let a = Matrix::new(2, 2, vec![1, 2, 3, 4]).unwrap();
/// let inverse = ring.inverse(&a, &Limits::none()).unwrap();
/// assert_eq!(ring.multiply(&a, &inverse, &Limits::none()), ring.scalar(2, &1));
/// ```
#[derive(Clone, Debug, PartialEq)]
pub struct Matrices<R> {
    base: R,
}

fn different_shapes() -> Error {
    Error::invalid("the matrices have different shapes")
}

fn need_square<E>(a: &Matrix<E>) -> Result<()> {
    if a.is_square() { Ok(()) } else { Err(Error::invalid("the matrix has to be square")) }
}

impl<R: Ring> Matrices<R> {
    /// The matrices with entries from this ring.
    pub fn new(base: R) -> Matrices<R> {
        Matrices { base }
    }

    /// The ring of the entries.
    pub fn base(&self) -> &R {
        &self.base
    }

    /// The matrix with nothing but zeros.
    pub fn zero(&self, rows: usize, columns: usize) -> Result<Matrix<R::Element>> {
        let mut entries = Vec::new();
        let count = rows.checked_mul(columns).ok_or(Error::Stopped(Stop::Memory))?;
        entries.try_reserve_exact(count).map_err(|_| Error::Stopped(Stop::Memory))?;
        entries.resize(count, self.base.zero());
        Matrix::new(rows, columns, entries)
    }

    /// The square matrix with `a` on the diagonal and zeros everywhere else.
    pub fn scalar(&self, size: usize, a: &R::Element) -> Result<Matrix<R::Element>> {
        let mut entries = self.zero(size, size)?.into_entries();
        entries.iter_mut().step_by(size + 1).for_each(|entry| *entry = a.clone());
        Matrix::new(size, size, entries)
    }

    /// The square matrix that changes nothing in a product.
    pub fn identity(&self, size: usize) -> Result<Matrix<R::Element>> {
        self.scalar(size, &self.base.one())
    }

    /// Whether all entries are zero.
    pub fn is_zero(&self, a: &Matrix<R::Element>) -> bool {
        a.entries().iter().all(|x| self.base.is_zero(x))
    }

    fn join(
        &self,
        a: &Matrix<R::Element>,
        b: &Matrix<R::Element>,
        both: impl Fn(&R::Element, &R::Element) -> R::Element,
    ) -> Result<Matrix<R::Element>> {
        if (a.rows(), a.columns()) != (b.rows(), b.columns()) {
            return Err(different_shapes());
        }
        let entries = a.entries().iter().zip(b.entries()).map(|(a, b)| both(a, b)).collect();
        Matrix::new(a.rows(), a.columns(), entries)
    }

    /// `a + b`.
    pub fn add(
        &self,
        a: &Matrix<R::Element>,
        b: &Matrix<R::Element>,
    ) -> Result<Matrix<R::Element>> {
        self.join(a, b, |a, b| self.base.add(a, b))
    }

    /// `a - b`.
    pub fn sub(
        &self,
        a: &Matrix<R::Element>,
        b: &Matrix<R::Element>,
    ) -> Result<Matrix<R::Element>> {
        self.join(a, b, |a, b| self.base.sub(a, b))
    }

    /// `-a`.
    pub fn negate(&self, a: &Matrix<R::Element>) -> Matrix<R::Element> {
        a.map(|x| self.base.negate(x))
    }

    /// Every entry times `factor`.
    pub fn scale(&self, a: &Matrix<R::Element>, factor: &R::Element) -> Matrix<R::Element> {
        a.map(|x| self.base.mul(x, factor))
    }

    /// The product `a * b`.
    pub fn multiply(
        &self,
        a: &Matrix<R::Element>,
        b: &Matrix<R::Element>,
        limits: &Limits,
    ) -> Result<Matrix<R::Element>> {
        if a.columns() != b.rows() {
            let [m, n] = [a.columns(), b.rows()];
            let why = format!("a matrix with {m} columns times one with {n} rows has no product");
            return Err(Error::invalid(why));
        }
        let shape = [a.rows(), a.columns(), b.columns()];
        let entries = self.base.mul_matrices(shape, a.entries(), b.entries(), limits)?;
        Matrix::new(a.rows(), b.columns(), entries)
    }

    /// A square matrix to a power.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_matrix::{Matrices, Matrix};
    /// use sorrel_ring::ZZ;
    /// let ring = Matrices::new(ZZ);
    /// let a = Matrix::new(2, 2, [1, 1, 1, 0].map(sorrel_int::Integer::from).to_vec()).unwrap();
    /// let power = ring.power(&a, 10, &Limits::none()).unwrap();
    /// assert_eq!(power.get(0, 1), Some(&55.into())); // a number of Fibonacci
    /// ```
    pub fn power(
        &self,
        a: &Matrix<R::Element>,
        exponent: u64,
        limits: &Limits,
    ) -> Result<Matrix<R::Element>> {
        need_square(a)?;
        let mut power = self.identity(a.rows())?;
        for place in (0..64 - exponent.leading_zeros()).rev() {
            power = self.multiply(&power, &power, limits)?;
            if exponent >> place & 1 == 1 {
                power = self.multiply(&power, a, limits)?;
            }
        }
        Ok(power)
    }

    /// The sum of the entries on the diagonal.
    pub fn trace(&self, a: &Matrix<R::Element>) -> Result<R::Element> {
        need_square(a)?;
        let mut sum = self.base.zero();
        let diagonal = a.entries().iter().step_by(a.columns() + 1);
        diagonal.for_each(|x| self.base.add_to(&mut sum, x));
        Ok(sum)
    }

    /// The matrix whose product with a square `a` is the determinant of `a` times the identity.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_matrix::{Matrices, Matrix};
    /// use sorrel_ring::ResiduesModN;
    /// let ring = Matrices::new(ResiduesModN::new(10).unwrap());
    /// let a = Matrix::new(2, 2, vec![1, 2, 3, 4]).unwrap();
    /// assert_eq!(ring.adjugate(&a, &Limits::none()).unwrap().entries(), [4, 8, 7, 1]);
    /// ```
    pub fn adjugate(&self, a: &Matrix<R::Element>, limits: &Limits) -> Result<Matrix<R::Element>> {
        need_square(a)?;
        general::adjugate(self, a, &general::charpoly(&self.base, a, limits)?, limits)
    }
}

impl<R: Entries> Matrices<R> {
    /// The determinant.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_matrix::{Matrices, Matrix};
    /// use sorrel_ring::ResiduesModN;
    /// let ring = Matrices::new(ResiduesModN::new(10).unwrap());
    /// let a = Matrix::new(2, 2, vec![1, 2, 3, 4]).unwrap();
    /// assert_eq!(ring.determinant(&a, &Limits::none()), Ok(8));
    /// ```
    pub fn determinant(&self, a: &Matrix<R::Element>, limits: &Limits) -> Result<R::Element> {
        need_square(a)?;
        match a.rows() {
            0..=3 => Ok(general::small_determinant(&self.base, a)),
            _ => self.base.matrix_determinant(a, limits),
        }
    }

    /// The characteristic polynomial, which is the determinant of x - a: its coefficients from the
    /// constant one on.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_matrix::{Matrices, Matrix};
    /// use sorrel_ring::PrimeField;
    /// let ring = Matrices::new(PrimeField::new(7).unwrap());
    /// let a = Matrix::new(2, 2, vec![1, 2, 3, 4]).unwrap();
    /// // x^2 - 5 x - 2
    /// assert_eq!(ring.charpoly(&a, &Limits::none()), Ok(vec![5, 2, 1]));
    /// ```
    pub fn charpoly(&self, a: &Matrix<R::Element>, limits: &Limits) -> Result<Vec<R::Element>> {
        need_square(a)?;
        self.base.matrix_charpoly(a, limits)
    }

    /// The matrix whose product with `a` is the identity, or an error if there is none.
    pub fn inverse(&self, a: &Matrix<R::Element>, limits: &Limits) -> Result<Matrix<R::Element>> {
        need_square(a)?;
        self.base.matrix_inverse(a, limits)
    }

    /// The largest number of rows of which none is a sum of multiples of the others.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_int::Integer;
    /// use sorrel_matrix::{Matrices, Matrix};
    /// use sorrel_ring::ZZ;
    /// let a = Matrix::new(2, 2, [1, 2, 3, 6].map(Integer::from).to_vec()).unwrap();
    /// assert_eq!(Matrices::new(ZZ).rank(&a, &Limits::none()), Ok(1));
    /// ```
    pub fn rank(&self, a: &Matrix<R::Element>, limits: &Limits) -> Result<usize> {
        self.base.matrix_rank(a, limits)
    }

    /// The reduced echelon form over a field.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_matrix::{Matrices, Matrix};
    /// use sorrel_ring::PrimeField;
    /// let ring = Matrices::new(PrimeField::new(7).unwrap());
    /// let a = Matrix::new(2, 3, vec![1, 2, 3, 1, 2, 4]).unwrap();
    /// let echelon = ring.echelon(&a, &Limits::none()).unwrap();
    /// assert_eq!(echelon.pivots, [0, 2]);
    /// assert_eq!(echelon.matrix.entries(), [1, 2, 0, 0, 0, 1]);
    /// ```
    pub fn echelon(&self, a: &Matrix<R::Element>, limits: &Limits) -> Result<Echelon<R::Element>> {
        self.base.matrix_echelon(a, limits)
    }

    /// The only matrix x with a * x = b over a field, or an error if there is none or more than one.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_matrix::{Matrices, Matrix};
    /// use sorrel_ring::PrimeField;
    /// let ring = Matrices::new(PrimeField::new(7).unwrap());
    /// let a = Matrix::new(2, 2, vec![1, 2, 3, 4]).unwrap();
    /// let b = Matrix::new(2, 1, vec![5, 4]).unwrap();
    /// assert_eq!(ring.solve(&a, &b, &Limits::none()).unwrap().entries(), [1, 2]);
    /// ```
    pub fn solve(
        &self,
        a: &Matrix<R::Element>,
        b: &Matrix<R::Element>,
        limits: &Limits,
    ) -> Result<Matrix<R::Element>> {
        if a.rows() != b.rows() {
            return Err(different_shapes());
        }
        self.base.matrix_solve(a, b, limits)
    }

    /// Columns whose multiples add up to every x with a * x = 0 over a field, and none of which can be
    /// left out.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_matrix::{Matrices, Matrix};
    /// use sorrel_ring::PrimeField;
    /// let ring = Matrices::new(PrimeField::new(7).unwrap());
    /// let a = Matrix::new(1, 3, vec![1, 2, 3]).unwrap();
    /// let kernel = ring.kernel(&a, &Limits::none()).unwrap();
    /// assert_eq!(kernel.entries(), [5, 4, 1, 0, 0, 1]);
    /// ```
    pub fn kernel(&self, a: &Matrix<R::Element>, limits: &Limits) -> Result<Matrix<R::Element>> {
        let Echelon { matrix, pivots } = self.echelon(a, limits)?;
        let free: Vec<usize> = others(a.columns(), &pivots).collect();
        let mut entries = self.zero(a.columns(), free.len())?.into_entries();
        for (i, column) in free.iter().enumerate() {
            entries[column * free.len() + i] = self.base.one();
            for (row, pivot) in pivots.iter().enumerate() {
                entries[pivot * free.len() + i] = self.base.negate(&matrix.row(row)[*column]);
            }
        }
        Matrix::new(a.columns(), free.len(), entries)
    }
}

/// The numbers below `end` that are not in an ascending list.
pub(crate) fn others(end: usize, list: &[usize]) -> impl Iterator<Item = usize> {
    (0..end).filter(|i| list.binary_search(i).is_err())
}
