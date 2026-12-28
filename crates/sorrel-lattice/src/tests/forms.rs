use super::{NONE, integers, random_integer, random_matrix, rows_of};
use crate::hermite::{by_euclid, by_pernet_stein, modular};
use crate::{
    hermite_form, hermite_form_transform, invariant_factors, smith_form, smith_form_transform,
};
use sorrel_base::{Error, Limits, Random, Stop};
use sorrel_int::Integer;
use sorrel_matrix::{Matrices, Matrix};
use sorrel_ring::ZZ;

/// The column of the first entry that is not zero, in each row that has one.
fn pivots_of(rows: &[Vec<Integer>]) -> Vec<(usize, usize)> {
    let first =
        |(i, row): (usize, &Vec<Integer>)| row.iter().position(|x| !x.is_zero()).map(|j| (i, j));
    rows.iter().enumerate().filter_map(first).collect()
}

/// Whether h is a Hermite form, by the definition.
fn is_hermite_form(h: &Matrix<Integer>) -> bool {
    let rows = rows_of(h);
    let pivots = pivots_of(&rows);
    let zeros_last = pivots.iter().enumerate().all(|(place, &(i, _))| place == i);
    let is_echelon = pivots.windows(2).all(|pair| pair[0].1 < pair[1].1);
    let is_reduced = |&(i, j): &(usize, usize)| {
        let pivot = &rows[i][j];
        !pivot.is_negative() && rows[..i].iter().all(|row| !row[j].is_negative() && row[j] < *pivot)
    };
    zeros_last && is_echelon && pivots.iter().all(is_reduced)
}

/// Takes multiples of the pivot rows of a Hermite form h from a row, and says whether that leaves
/// zero. Then the row is a combination of the rows of h.
fn is_combination(mut row: Vec<Integer>, h: &[Vec<Integer>], pivots: &[(usize, usize)]) -> bool {
    for &(i, j) in pivots {
        let Some(q) = row[j].checked_quotient(&h[i][j]) else { return false };
        row.iter_mut().zip(&h[i]).for_each(|(x, y)| x.subtract_product(&q, y));
    }
    row.iter().all(Integer::is_zero)
}

/// Checks the Hermite form of a by the definition: it is a Hermite form, each row of a is a
/// combination of its rows, and it is u * a for the integer matrix u of the transformation, whose
/// determinant is 1 or -1. So both span the same lattice, which has only one Hermite form.
fn check_hermite(a: &Matrix<Integer>) -> Matrix<Integer> {
    let h = hermite_form(a, &NONE).unwrap();
    assert!(is_hermite_form(&h), "{a:?} gives {h:?}");
    let rows = rows_of(&h);
    let pivots = pivots_of(&rows);
    assert!(rows_of(a).into_iter().all(|row| is_combination(row, &rows, &pivots)), "{a:?}");
    let (other, u) = hermite_form_transform(a, &NONE).unwrap();
    assert_eq!(other, h);
    let matrices = Matrices::new(ZZ);
    assert_eq!(matrices.multiply(&u, a, &NONE).unwrap(), h);
    assert_eq!(matrices.determinant(&u, &NONE).unwrap().abs(), Integer::ONE);
    h
}

/// The methods of Pernet and Stein and of Euclid give the same form. The first one has to apply if
/// the rank is at least 3.
fn check_methods(a: &Matrix<Integer>) {
    let shape = (a.rows(), a.columns());
    let euclid = by_euclid(a, &NONE).unwrap().into_matrix(shape.0, shape.1).unwrap();
    assert!(is_hermite_form(&euclid), "{a:?}");
    let rank = Matrices::new(ZZ).rank(a, &NONE).unwrap();
    let Some(form) = by_pernet_stein(a, &NONE).unwrap() else {
        assert!(rank < 3, "{a:?}");
        return;
    };
    assert_eq!(form.into_matrix(shape.0, shape.1).unwrap(), euclid, "{a:?}");
}

/// All matrices of a shape with entries from `low` to `high`.
fn all_matrices(rows: usize, columns: usize, low: i64, high: i64) -> Vec<Matrix<Integer>> {
    let count = rows * columns;
    let base = (high - low + 1) as usize;
    let digits = |mut n: usize| -> Vec<i64> {
        let mut entries = Vec::with_capacity(count);
        for _ in 0..count {
            entries.push(low + (n % base) as i64);
            n /= base;
        }
        entries
    };
    (0..base.pow(count as u32)).map(|n| integers(rows, columns, &digits(n))).collect()
}

/// A random matrix of a rank, as the product of two random matrices.
fn random_of_rank(
    random: &mut Random,
    shape: (usize, usize),
    rank: usize,
    bits: usize,
) -> Matrix<Integer> {
    let left = random_matrix(random, shape.0, rank, bits);
    let right = random_matrix(random, rank, shape.1, bits);
    Matrices::new(ZZ).multiply(&left, &right, &NONE).unwrap()
}

#[test]
fn small_hermite_forms_are_known() {
    let h = check_hermite(&integers(2, 2, &[2, 4, 3, 5]));
    assert_eq!(h, integers(2, 2, &[1, 1, 0, 2]));
    let h = check_hermite(&integers(3, 3, &[0, 0, 0, 4, 6, 8, -2, -3, 3]));
    assert_eq!(h, integers(3, 3, &[2, 3, 11, 0, 0, 14, 0, 0, 0]));
    let h = check_hermite(&integers(2, 3, &[0, 0, 5, 0, 0, -15]));
    assert_eq!(h, integers(2, 3, &[0, 0, 5, 0, 0, 0]));
    let h = check_hermite(&integers(3, 1, &[6, -10, 15]));
    assert_eq!(h, integers(3, 1, &[1, 0, 0]));
    let h = check_hermite(&integers(1, 3, &[-6, 10, 15]));
    assert_eq!(h, integers(1, 3, &[6, -10, -15]));
}

#[test]
fn empty_and_zero_matrices_have_hermite_forms() {
    for (rows, columns) in [(0, 0), (0, 3), (3, 0), (1, 1), (2, 5), (5, 2)] {
        let zero = Matrices::new(ZZ).zero(rows, columns).unwrap();
        assert_eq!(check_hermite(&zero), zero);
    }
    let identity = Matrices::new(ZZ).identity(20).unwrap();
    assert_eq!(check_hermite(&identity), identity);
    let negative = Matrices::new(ZZ).scalar(20, &Integer::from(-3)).unwrap();
    assert_eq!(check_hermite(&negative), Matrices::new(ZZ).scalar(20, &Integer::from(3)).unwrap());
}

#[test]
fn all_small_matrices_have_right_hermite_forms() {
    for (rows, columns, low, high) in
        [(2, 2, -2, 2), (1, 3, -3, 3), (3, 1, -3, 3), (2, 3, -1, 1), (3, 2, -1, 1)]
    {
        for a in all_matrices(rows, columns, low, high) {
            check_hermite(&a);
        }
    }
}

#[test]
fn all_small_matrices_agree_by_both_methods() {
    for a in all_matrices(3, 3, -1, 1) {
        check_methods(&a);
    }
}

#[test]
fn random_hermite_forms_are_right() {
    let mut random = Random::new(1);
    for round in 0..300 {
        let shape = (random.below(7), random.below(7));
        let bits = 1 + random.below(6);
        let a = if round % 3 == 0 {
            let rank = random.below(shape.0.min(shape.1) + 1);
            random_of_rank(&mut random, shape, rank, bits)
        } else {
            random_matrix(&mut random, shape.0, shape.1, bits)
        };
        check_hermite(&a);
    }
}

#[test]
fn both_methods_agree_on_random_matrices() {
    let mut random = Random::new(2);
    for round in 0..400 {
        let shape = (3 + random.below(10), 3 + random.below(10));
        let bits = 1 + random.below(12);
        let rank = 3 + random.below(shape.0.min(shape.1) - 2);
        let a = match round % 4 {
            0 => random_of_rank(&mut random, shape, rank, bits),
            _ => random_matrix(&mut random, shape.0, shape.1, bits),
        };
        check_methods(&a);
    }
}

/// Matrices whose structure makes the choices of Pernet and Stein's method hard: a row that is a
/// unit vector, equal rows, a zero column at the start, and rows that only differ in the last
/// column.
fn awkward_matrices(random: &mut Random, size: usize) -> Vec<Matrix<Integer>> {
    let mut out = Vec::new();
    let mut a = random_matrix(random, size, size, 4);
    a.entries_mut()[..size]
        .iter_mut()
        .enumerate()
        .for_each(|(j, x)| *x = Integer::from(i64::from(j + 1 == size)));
    out.push(a.clone());
    let row = a.row(1).to_vec();
    a.entries_mut()[2 * size..3 * size].clone_from_slice(&row);
    out.push(a.clone());
    let mut b = random_matrix(random, size, size, 4);
    b.entries_mut().iter_mut().step_by(size).for_each(|x| *x = Integer::ZERO);
    out.push(b);
    let base = random_matrix(random, 1, size, 6);
    let entries = (0..size * size)
        .map(|i| {
            base.row(0)[i % size].clone()
                + Integer::from(i64::from(i % size + 1 == size) * (i / size) as i64)
        })
        .collect();
    out.push(Matrix::new(size, size, entries).unwrap());
    let mut c = Matrices::new(ZZ).scalar(size, &Integer::from(6)).unwrap();
    c.entries_mut()[size - 1] = Integer::from(4);
    out.push(c);
    out
}

#[test]
fn both_methods_agree_on_awkward_matrices() {
    let mut random = Random::new(3);
    for size in 3..12 {
        for a in awkward_matrices(&mut random, size) {
            check_methods(&a);
            check_methods(&a.transposed());
            check_hermite(&a);
        }
    }
}

#[test]
fn large_hermite_forms_are_right() {
    let mut random = Random::new(4);
    for (shape, rank, bits) in [
        ((30, 30), 30, 8),
        ((40, 20), 20, 5),
        ((20, 40), 20, 5),
        ((30, 30), 21, 3),
        ((24, 24), 24, 40),
    ] {
        let a = random_of_rank(&mut random, shape, rank, bits);
        check_methods(&a);
        check_hermite(&a);
    }
    let a = random_matrix(&mut random, 50, 50, 8);
    let h = check_hermite(&a);
    let pivots: Integer = (0..50).map(|i| h.row(i)[i].clone()).fold(Integer::ONE, |p, x| p * x);
    assert_eq!(pivots, Matrices::new(ZZ).determinant(&a, &NONE).unwrap().abs());
}

#[test]
fn hermite_forms_modulo_a_multiple_of_the_determinant_are_right() {
    let mut random = Random::new(5);
    for round in 0..200 {
        let size = 1 + random.below(8);
        let a = random_matrix(&mut random, size + round % 3, size, 1 + round % 7);
        let square = a.part(0..size, 0..size).unwrap();
        let determinant = Matrices::new(ZZ).determinant(&square, &NONE).unwrap().abs();
        if determinant.is_zero() {
            continue;
        }
        let euclid = by_euclid(&a, &NONE).unwrap();
        for d in [determinant.clone(), determinant * Integer::from(12)] {
            let form = modular(rows_of(&a), &d, &NONE).unwrap();
            assert_eq!(form.rows, euclid.rows, "{a:?} modulo {d}");
        }
    }
}

/// The gcd of all determinants of k rows and k columns, for each k from 1 on.
fn gcds_of_minors(a: &Matrix<Integer>) -> Vec<Integer> {
    let size = a.rows().min(a.columns());
    let subsets = |n: usize, k: usize| -> Vec<Vec<usize>> {
        (0..1usize << n)
            .filter(|m| m.count_ones() as usize == k)
            .map(|m| (0..n).filter(|i| m >> i & 1 == 1).collect())
            .collect()
    };
    let minor = |rows: &Vec<usize>, columns: &Vec<usize>| {
        Matrices::new(ZZ).determinant(&a.select(rows, columns).unwrap(), &NONE).unwrap()
    };
    let gcd = |k: usize| {
        let (rows, columns) = (subsets(a.rows(), k), subsets(a.columns(), k));
        rows.iter()
            .flat_map(|r| columns.iter().map(move |c| (r, c)))
            .fold(Integer::ZERO, |g, (r, c)| g.gcd(&minor(r, c)))
    };
    (1..=size).map(gcd).collect()
}

/// Checks that s is u * a * v for the transformation of the Smith form, whose matrices have
/// determinant 1 or -1.
fn check_smith_transform(a: &Matrix<Integer>, s: &Matrix<Integer>) {
    let (other, u, v) = smith_form_transform(a, &NONE).unwrap();
    assert_eq!(&other, s, "{a:?}");
    let matrices = Matrices::new(ZZ);
    let product = matrices.multiply(&matrices.multiply(&u, a, &NONE).unwrap(), &v, &NONE).unwrap();
    assert_eq!(&product, s);
    assert_eq!(matrices.determinant(&u, &NONE).unwrap().abs(), Integer::ONE);
    assert_eq!(matrices.determinant(&v, &NONE).unwrap().abs(), Integer::ONE);
}

/// Checks the Smith form of a: it is diagonal with the invariant factors, each divides the next,
/// it is u * a * v for the matrices of the transformation, and for small matrices the products of
/// the factors are the gcds of the minors.
fn check_smith(a: &Matrix<Integer>) -> Vec<Integer> {
    let factors = invariant_factors(a, &NONE).unwrap();
    assert_eq!(factors.len(), a.rows().min(a.columns()));
    let divides = |pair: &[Integer]| {
        pair[1].is_zero() || (!pair[0].is_zero() && pair[1].checked_quotient(&pair[0]).is_some())
    };
    assert!(
        factors.windows(2).all(divides) && factors.iter().all(|x| !x.is_negative()),
        "{a:?}: {factors:?}"
    );
    let s = smith_form(a, &NONE).unwrap();
    let on_diagonal = |n: usize| {
        let (i, j) = (n / a.columns(), n % a.columns());
        if i == j { factors[i].clone() } else { Integer::ZERO }
    };
    assert_eq!(s.entries(), (0..a.rows() * a.columns()).map(on_diagonal).collect::<Vec<_>>());
    check_smith_transform(a, &s);
    if a.rows().max(a.columns()) <= 5 {
        let mut product = Integer::ONE;
        for (factor, gcd) in factors.iter().zip(gcds_of_minors(a)) {
            product *= factor;
            assert_eq!(product, gcd, "{a:?}");
        }
    }
    factors
}

#[test]
fn small_smith_forms_are_known() {
    let factors = check_smith(&integers(3, 3, &[12, 6, 4, 3, 9, 6, 2, 16, 14]));
    assert_eq!(factors, [1, 10, 30].map(Integer::from));
    let factors = check_smith(&integers(2, 3, &[2, 4, 4, -6, 6, 12]));
    assert_eq!(factors, [2, 6].map(Integer::from));
    let factors = check_smith(&integers(3, 3, &[0, 0, 0, 0, 4, 0, 0, 0, 6]));
    assert_eq!(factors, [2, 12, 0].map(Integer::from));
    let factors = check_smith(&integers(4, 1, &[0, -4, 6, 0]));
    assert_eq!(factors, [Integer::from(2)]);
    for (rows, columns) in [(0, 0), (0, 2), (2, 0), (2, 2), (1, 3)] {
        let zero = Matrices::new(ZZ).zero(rows, columns).unwrap();
        assert!(check_smith(&zero).iter().all(Integer::is_zero));
    }
}

#[test]
fn all_small_matrices_have_right_smith_forms() {
    for (rows, columns, low, high) in [(2, 2, -3, 3), (2, 3, -1, 1), (3, 2, -1, 1)] {
        for a in all_matrices(rows, columns, low, high) {
            check_smith(&a);
        }
    }
}

#[test]
fn random_smith_forms_are_right() {
    let mut random = Random::new(6);
    for round in 0..200 {
        let shape = (1 + random.below(5), 1 + random.below(5));
        let bits = 1 + random.below(5);
        let rank = random.below(shape.0.min(shape.1) + 1);
        let a = match round % 3 {
            0 => random_of_rank(&mut random, shape, rank, bits),
            _ => random_matrix(&mut random, shape.0, shape.1, bits),
        };
        check_smith(&a);
    }
}

#[test]
fn smith_forms_of_structured_matrices_are_right() {
    let mut random = Random::new(7);
    // Diagonal matrices whose entries share factors in all orders.
    let diagonal = [12, 18, 8, 27, 1, 0, 30].map(Integer::from);
    let a = Matrices::new(ZZ).scalar(7, &Integer::ONE).unwrap();
    let a = Matrix::new(
        7,
        7,
        a.entries()
            .iter()
            .enumerate()
            .map(|(n, _)| if n % 8 == 0 { diagonal[n / 8].clone() } else { Integer::ZERO })
            .collect(),
    )
    .unwrap();
    let factors = check_smith(&a);
    assert_eq!(factors, [1, 1, 6, 6, 36, 1080, 0].map(Integer::from));
    // A product with a known Smith form in between.
    let middle = Matrix::new(
        4,
        4,
        [2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0].map(Integer::from).to_vec(),
    )
    .unwrap();
    for _ in 0..20 {
        let (u, v) = (unimodular(&mut random, 4), unimodular(&mut random, 4));
        let matrices = Matrices::new(ZZ);
        let a =
            matrices.multiply(&matrices.multiply(&u, &middle, &NONE).unwrap(), &v, &NONE).unwrap();
        assert_eq!(check_smith(&a), [2, 6, 12, 0].map(Integer::from));
    }
}

/// A random matrix with determinant 1, as a product of a lower and an upper triangular matrix with
/// ones on the diagonal.
fn unimodular(random: &mut Random, size: usize) -> Matrix<Integer> {
    let triangle = |random: &mut Random, lower: bool| {
        let entry = |n: usize| match (n / size, n % size) {
            (i, j) if i == j => Integer::ONE,
            (i, j) if (i > j) == lower => random_integer(random, 3),
            _ => Integer::ZERO,
        };
        Matrix::new(size, size, (0..size * size).map(entry).collect()).unwrap()
    };
    let (lower, upper) = (triangle(random, true), triangle(random, false));
    Matrices::new(ZZ).multiply(&lower, &upper, &NONE).unwrap()
}

#[test]
fn large_smith_forms_are_right() {
    let mut random = Random::new(8);
    let a = random_matrix(&mut random, 40, 40, 8);
    let factors = check_smith(&a);
    let product = factors.iter().fold(Integer::ONE, |p, x| p * x);
    assert_eq!(product, Matrices::new(ZZ).determinant(&a, &NONE).unwrap().abs());
    let a = random_of_rank(&mut random, (30, 20), 15, 3);
    let factors = check_smith(&a);
    assert!(
        factors[..15].iter().all(|x| !x.is_zero()) && factors[15..].iter().all(Integer::is_zero)
    );
}

#[test]
fn limits_stop_the_forms() {
    let mut random = Random::new(9);
    let a = random_matrix(&mut random, 60, 60, 30);
    let limits = Limits::none().with_seconds(0.0).unwrap();
    assert_eq!(hermite_form(&a, &limits), Err(Error::Stopped(Stop::Time)));
    assert_eq!(smith_form(&a, &limits), Err(Error::Stopped(Stop::Time)));
    assert_eq!(by_euclid(&a, &limits).err(), Some(Error::Stopped(Stop::Time)));
}
