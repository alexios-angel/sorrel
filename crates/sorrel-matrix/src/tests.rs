//! Every algorithm against a slow one that is easy to read.

use crate::{Echelon, Entries, Matrices, Matrix, general};
use sorrel_base::{Error, Limits, Random};
use sorrel_finite::{ExtensionField, PolyResiduesModF, SmallField};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::PolyRing;
use sorrel_ring::{
    Field, LongPrimeField, LongResiduesModN, PrimeField, QQ, ResiduesModN, Ring, ZZ,
};
use std::cmp::Ordering;

/// Shapes on both sides of every place where an algorithm changes its way.
const SHAPES: [[usize; 2]; 14] = [
    [0, 0],
    [0, 3],
    [3, 0],
    [1, 1],
    [2, 5],
    [4, 4],
    [7, 3],
    [8, 9],
    [9, 9],
    [13, 13],
    [12, 20],
    [20, 11],
    [17, 17],
    [18, 34],
];

/// A ring with a way to make elements that look random.
struct Sample<R: Ring> {
    matrices: Matrices<R>,
    element: fn(&R, &mut Random) -> R::Element,
}

/// An integer, often 0, sometimes of more than one digit.
fn integer(random: &mut Random) -> Integer {
    match random.below(6) {
        0 | 1 => Integer::ZERO,
        2 | 3 => Integer::from(random.below(7)) - 3,
        4 => Integer::from(random.word()) - Integer::from(random.word()),
        _ => Integer::from(random.word()) * Integer::from(random.word()) - 5,
    }
}

fn small_integer(random: &mut Random) -> Integer {
    Integer::from(random.below(19)) - 9
}

impl<R: Entries> Sample<R> {
    fn matrix(&self, random: &mut Random, [rows, columns]: [usize; 2]) -> Matrix<R::Element> {
        let entry = |_| (self.element)(self.matrices.base(), random);
        Matrix::new(rows, columns, (0..rows * columns).map(entry).collect()).unwrap()
    }

    /// A product through a narrow place, so that the rank is not above `rank`.
    fn narrow(&self, random: &mut Random, shape: [usize; 2], rank: usize) -> Matrix<R::Element> {
        let [left, right] =
            [self.matrix(random, [shape[0], rank]), self.matrix(random, [rank, shape[1]])];
        self.matrices.multiply(&left, &right, &Limits::none()).unwrap()
    }

    /// Determinants and characteristic polynomials against Berkowitz's algorithm, which uses nothing but
    /// sums and products. That is slow for entries that grow, so `most` limits the size.
    fn square(&self, seed: u64, most: usize) {
        let (ring, none, mut random) = (&self.matrices, Limits::none(), Random::new(seed));
        for size in (0..=most.min(9)).chain(12..=most) {
            // One matrix in four gets a determinant of 0.
            let rank = if random.below(4) == 0 { size.saturating_sub(1) } else { size };
            let a = self.narrow(&mut random, [size, size], rank);
            let charpoly = general::charpoly(ring.base(), &a, &none).unwrap();
            assert_eq!(ring.charpoly(&a, &none).as_ref(), Ok(&charpoly));
            let constant = charpoly[0].clone();
            let determinant = if size % 2 == 0 { constant } else { ring.base().negate(&constant) };
            assert_eq!(ring.determinant(&a, &none).as_ref(), Ok(&determinant));
            self.inverse(&a, &determinant);
        }
    }

    fn inverse(&self, a: &Matrix<R::Element>, determinant: &R::Element) {
        let (ring, none) = (&self.matrices, Limits::none());
        let adjugate = ring.adjugate(a, &none).unwrap();
        assert_eq!(ring.multiply(a, &adjugate, &none), ring.scalar(a.rows(), determinant));
        match ring.inverse(a, &none) {
            Ok(b) => assert_eq!(ring.multiply(a, &b, &none), ring.identity(a.rows())),
            Err(error) => {
                assert!(matches!(error, Error::NotInvertible(_)), "{error}");
                assert!(ring.base().inverse(determinant).is_err());
            }
        }
    }
}

/// The reduced echelon form as in a textbook, one column after the other.
fn textbook<F: Field>(field: &F, a: &Matrix<F::Element>) -> Echelon<F::Element> {
    let mut rows: Vec<Vec<F::Element>> = (0..a.rows()).map(|i| a.row(i).to_vec()).collect();
    let mut pivots = Vec::new();
    for column in 0..a.columns() {
        let top = pivots.len();
        let Some(place) = (top..rows.len()).find(|&i| !field.is_zero(&rows[i][column])) else {
            continue;
        };
        rows.swap(top, place);
        let inverse = field.inverse(&rows[top][column]).unwrap();
        field.scale(&mut rows[top], &inverse);
        let pivot = rows[top].clone();
        for (_, row) in rows.iter_mut().enumerate().filter(|(i, _)| *i != top) {
            let factor = field.negate(&row[column]);
            field.add_multiple(row, &factor, &pivot);
        }
        pivots.push(column);
    }
    Echelon { matrix: Matrix::new(a.rows(), a.columns(), rows.concat()).unwrap(), pivots }
}

impl<F: Field + Entries> Sample<F> {
    /// Echelon forms, kernels and solutions for matrices of every shape and rank.
    fn echelon(&self, seed: u64) {
        let (ring, none, mut random) = (&self.matrices, Limits::none(), Random::new(seed));
        for shape in SHAPES {
            for rank in [0, 1, shape[1] / 2, shape[0].min(shape[1])] {
                let a = self.narrow(&mut random, shape, rank);
                let expected = textbook(ring.base(), &a);
                let found = expected.pivots.len();
                assert_eq!(ring.echelon(&a, &none), Ok(expected), "{shape:?}");
                assert_eq!(ring.rank(&a, &none), Ok(found));
                let kernel = ring.kernel(&a, &none).unwrap();
                assert_eq!(kernel.columns(), shape[1] - found);
                assert!(ring.is_zero(&ring.multiply(&a, &kernel, &none).unwrap()));
                assert_eq!(ring.rank(&kernel, &none), Ok(kernel.columns()));
                self.solve(&mut random, &a, found);
            }
        }
    }

    fn solve(&self, random: &mut Random, a: &Matrix<F::Element>, rank: usize) {
        let (ring, none) = (&self.matrices, Limits::none());
        let x = self.matrix(random, [a.columns(), 3]);
        let b = ring.multiply(a, &x, &none).unwrap();
        match ring.solve(a, &b, &none) {
            Ok(solution) => assert_eq!((solution, rank), (x, a.columns())),
            Err(error) => {
                assert!(error.to_string().contains("more than one"), "{error}");
                assert!(rank < a.columns());
            }
        }
        // One more independent column on the right side makes the equations impossible.
        let b = self.matrix(random, [a.rows(), 1]);
        if ring.rank(&a.beside(&b).unwrap(), &none) == Ok(rank + 1) {
            let error = ring.solve(a, &b, &none).unwrap_err();
            assert!(error.to_string().contains("no solution"), "{error}");
        }
    }
}

fn from_integer<R: Ring>(ring: &R, random: &mut Random) -> R::Element {
    ring.integer(&integer(random))
}

#[test]
fn modulo_primes() {
    for (seed, p) in (1..).zip([2, 3, 7, 1_073_741_789, (1 << 62) - 57, u64::MAX - 58]) {
        let field = PrimeField::new(p).unwrap();
        let sample = Sample { matrices: Matrices::new(field), element: from_integer };
        sample.square(seed, 18);
        sample.echelon(seed);
    }
}

#[test]
fn modulo_a_long_prime() {
    let field = LongPrimeField::trusting(Integer::from(2).power(127) - 1).unwrap();
    let sample = Sample { matrices: Matrices::new(field), element: from_integer };
    sample.square(1, 18);
    sample.echelon(1);
}

#[test]
fn finite_fields() {
    let field = SmallField::new(3, 2, "a", &Limits::none()).unwrap();
    let element = |_: &SmallField, random: &mut Random| random.below(9) as u16;
    let sample = Sample { matrices: Matrices::new(field), element };
    sample.square(1, 18);
    sample.echelon(1);
    let base = PrimeField::new(1_073_741_789).unwrap();
    let field = ExtensionField::new(base, 3, "a", &Limits::none()).unwrap();
    let element = |field: &ExtensionField<PrimeField>, random: &mut Random| {
        let [a, b] = [0, 1].map(|_| field.integer(&integer(random)));
        field.add(&a, &field.mul(&b, &field.generator()))
    };
    let sample = Sample { matrices: Matrices::new(field), element };
    sample.square(2, 18);
    sample.echelon(2);
}

#[test]
fn fractions() {
    let element = |_: &_, random: &mut Random| {
        Fraction::new(small_integer(random), Integer::from(random.below(5)) + 1).unwrap()
    };
    let sample = Sample { matrices: Matrices::new(QQ), element };
    sample.square(1, 13);
    sample.echelon(1);
    let element = |_: &_, random: &mut Random| {
        Fraction::new(integer(random), integer(random).abs() + 1).unwrap()
    };
    let sample = Sample { matrices: Matrices::new(QQ), element };
    sample.square(2, 7);
}

#[test]
fn rings_that_are_not_fields() {
    let sample =
        |seed| Sample { matrices: Matrices::new(ZZ), element: from_integer }.square(seed, 18);
    (1..4).for_each(sample);
    let ring = ResiduesModN::new(60).unwrap();
    Sample { matrices: Matrices::new(ring), element: from_integer }.square(1, 18);
    let ring = LongResiduesModN::new(Integer::from(6).power(40)).unwrap();
    Sample { matrices: Matrices::new(ring), element: from_integer }.square(1, 18);
}

#[test]
fn polynomials_as_entries() {
    let ring = PolyRing::new(ZZ, "x");
    let element = |ring: &PolyRing<_>, random: &mut Random| {
        let [a, b] = [0, 1].map(|_| ring.integer(&small_integer(random)));
        ring.add(&a, &ring.mul(&b, &ring.generator()))
    };
    Sample { matrices: Matrices::new(ring), element }.square(1, 9);
    let field = PolyRing::new(PrimeField::new(5).unwrap(), "x");
    let x = field.generator();
    let modulus = field.mul(&x, &field.mul(&x, &x));
    let ring = PolyResiduesModF::new(field, &modulus, &Limits::none()).unwrap();
    let element = |ring: &PolyResiduesModF<PrimeField>, random: &mut Random| {
        let [a, b] = [0, 1].map(|_| ring.integer(&small_integer(random)));
        ring.add(&a, &ring.mul(&b, &ring.generator()))
    };
    Sample { matrices: Matrices::new(ring), element }.square(1, 9);
}

/// A matrix with 1 on the diagonal and 0 below it.
fn triangle(random: &mut Random, size: usize) -> Matrix<Integer> {
    let entry = |k: usize| match (k / size).cmp(&(k % size)) {
        Ordering::Equal => Integer::ONE,
        Ordering::Less => small_integer(random),
        Ordering::Greater => Integer::ZERO,
    };
    Matrix::new(size, size, (0..size * size).map(entry).collect()).unwrap()
}

/// Over the integers, an inverse exists only for a determinant of 1 or -1, which random matrices don't
/// have. Products of triangles do.
#[test]
fn integers_with_an_inverse() {
    let (ring, none, mut random) = (Matrices::new(ZZ), Limits::none(), Random::new(5));
    for size in [0, 1, 4, 13, 20] {
        let [upper, lower] = [0, 1].map(|_| triangle(&mut random, size));
        let a = ring.multiply(&upper, &lower.transposed(), &none).unwrap();
        assert_eq!(ring.determinant(&a, &none), Ok(Integer::ONE));
        let inverse = ring.inverse(&a, &none).unwrap();
        assert_eq!(ring.multiply(&a, &inverse, &none), ring.identity(size));
        assert_eq!(ring.rank(&a, &none), Ok(size));
        let twice = ring.scale(&a, &Integer::from(2));
        assert_eq!(ring.inverse(&twice, &none).is_ok(), size == 0);
    }
}

/// The rank of a matrix of integers is that of the same matrix over the fractions.
#[test]
fn ranks_of_integers() {
    let (none, mut random) = (Limits::none(), Random::new(6));
    let sample = Sample { matrices: Matrices::new(ZZ), element: from_integer };
    for shape in SHAPES {
        for rank in [1, shape[0] / 2, shape[1]] {
            let a = sample.narrow(&mut random, shape, rank);
            let expected = textbook(&QQ, &a.map(|x| x.clone().into())).pivots.len();
            assert_eq!(sample.matrices.rank(&a, &none), Ok(expected));
        }
    }
}

/// The first prime of the algorithms over the integers divides these determinants, or all entries.
#[test]
fn primes_that_divide_the_determinant() {
    let (ring, none) = (Matrices::new(ZZ), Limits::none());
    let p = Integer::from((1u64 << 62) - 57);
    let size = 14;
    let mut a = ring.identity(size).unwrap().into_entries();
    a[0] = p.clone();
    a[1] = Integer::from(3);
    let a = Matrix::new(size, size, a).unwrap();
    assert_eq!(ring.determinant(&a, &none), Ok(p.clone()));
    assert_eq!(ring.rank(&a, &none), Ok(size));
    let fractions = Matrices::new(QQ);
    let whole = a.map(|x| Fraction::from(x.clone()));
    let inverse = fractions.inverse(&whole, &none).unwrap();
    assert_eq!(fractions.multiply(&whole, &inverse, &none), fractions.identity(size));
    let a = ring.scale(&a, &p);
    assert_eq!(ring.determinant(&a, &none), Ok(p.power(size as u64 + 1)));
    let expected = textbook(&QQ, &whole);
    assert_eq!(fractions.echelon(&a.map(|x| x.clone().into()), &none), Ok(expected));
}

/// In base p, the first digits of these solutions belong to a much smaller number.
#[test]
fn solutions_that_look_short_at_first() {
    let (ring, none) = (Matrices::new(QQ), Limits::none());
    let p = Integer::from((1u64 << 62) - 57);
    for power in [2, 4, 6, 9] {
        let x = [p.power(power) + 5, -p.power(power)].map(Fraction::from).to_vec();
        let x = Matrix::new(2, 1, x).unwrap();
        assert_eq!(ring.solve(&ring.identity(2).unwrap(), &x, &none), Ok(x));
    }
}

#[test]
fn wrong_shapes_and_missing_features_are_refused() {
    let (ring, none) = (Matrices::new(ZZ), Limits::none());
    let a = ring.zero(2, 3).unwrap();
    assert!(ring.determinant(&a, &none).is_err());
    assert!(ring.charpoly(&a, &none).is_err());
    assert!(ring.inverse(&a, &none).is_err());
    assert!(ring.adjugate(&a, &none).is_err());
    assert!(ring.trace(&a).is_err());
    assert!(ring.power(&a, 2, &none).is_err());
    assert!(ring.multiply(&a, &a, &none).is_err());
    assert!(ring.add(&a, &a.transposed()).is_err());
    assert!(ring.solve(&a, &ring.zero(3, 1).unwrap(), &none).is_err());
    assert!(matches!(ring.echelon(&a, &none), Err(Error::Unsupported(_))));
    assert!(matches!(ring.solve(&a, &a, &none), Err(Error::Unsupported(_))));
    assert!(ring.zero(usize::MAX, 3).is_err());
    // An index can count these entries, with 64 bits and with 32, but no memory holds them.
    assert!(ring.zero(1 << (usize::BITS / 8 * 5), 1 << 10).is_err());
}

#[test]
fn long_calls_can_be_stopped() {
    let limits = Limits::none().with_seconds(0.02).unwrap();
    let sample = Sample { matrices: Matrices::new(ZZ), element: from_integer };
    let a = sample.matrix(&mut Random::new(7), [150, 150]);
    let ring = &sample.matrices;
    assert!(matches!(ring.determinant(&a, &limits), Err(Error::Stopped(_))));
    assert!(matches!(ring.charpoly(&a, &limits), Err(Error::Stopped(_))));
    assert!(matches!(ring.inverse(&a, &limits), Err(Error::Stopped(_))));
}
