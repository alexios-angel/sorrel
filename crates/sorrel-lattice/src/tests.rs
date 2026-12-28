use crate::exact;
use crate::lll::{Basis, Claim};
use crate::{
    Parameters, is_reduced, is_reduced_with_removal, lll, lll_transform, lll_with_removal,
};
use sorrel_base::{Error, Limits, Random, Stop};
use sorrel_int::{Fraction, Integer};
use sorrel_matrix::{Matrices, Matrix};
use sorrel_ring::{QQ, ZZ};

const NONE: Limits = Limits::none();

fn integers(rows: usize, columns: usize, entries: &[i64]) -> Matrix<Integer> {
    Matrix::new(rows, columns, entries.iter().map(|&x| Integer::from(x)).collect()).unwrap()
}

fn random_integer(random: &mut Random, bits: usize) -> Integer {
    let digits = random.digits(bits.div_ceil(64), 0);
    let size = &Integer::from_digits(false, &digits) >> (64 * digits.len() - bits);
    if random.word().is_multiple_of(2) { size } else { -size }
}

fn random_matrix(random: &mut Random, rows: usize, columns: usize, bits: usize) -> Matrix<Integer> {
    let entries = (0..rows * columns).map(|_| random_integer(random, bits)).collect();
    Matrix::new(rows, columns, entries).unwrap()
}

fn rows_of(a: &Matrix<Integer>) -> Vec<Vec<Integer>> {
    (0..a.rows()).map(|i| a.row(i).to_vec()).collect()
}

/// The Gram-Schmidt coefficients and squared lengths of b*, with fractions, from the definition.
/// Nothing if the rows depend on each other.
fn gram_schmidt(rows: &[Vec<Integer>]) -> Option<(Vec<Vec<Fraction>>, Vec<Fraction>)> {
    let mut stars: Vec<Vec<Fraction>> = Vec::new();
    let (mut mu, mut lengths) = (Vec::new(), Vec::new());
    for row in rows {
        let row: Vec<Fraction> = row.iter().cloned().map(Fraction::from).collect();
        let coefficient = |(star, length): (&Vec<Fraction>, &Fraction)| {
            Fraction::dot(&row, star).divide(length).unwrap()
        };
        let coefficients: Vec<Fraction> = stars.iter().zip(&lengths).map(coefficient).collect();
        let mut star = row;
        for (c, other) in coefficients.iter().zip(&stars) {
            star.iter_mut().zip(other).for_each(|(x, y)| *x -= &(c * y));
        }
        let length = Fraction::dot(&star, &star);
        if length.is_zero() {
            return None;
        }
        stars.push(star);
        mu.push(coefficients);
        lengths.push(length);
    }
    Some((mu, lengths))
}

/// Reducedness from the definition: the first `kept` rows after the zero rows are reduced, and the
/// others have b* longer than the bound.
fn slow_is_reduced(
    rows: &[Vec<Integer>],
    parameters: &Parameters,
    kept: usize,
    bound: i64,
) -> bool {
    let zeros = rows.iter().take_while(|row| row.iter().all(Integer::is_zero)).count();
    let Some((mu, lengths)) = gram_schmidt(&rows[zeros..]) else { return false };
    let (delta, eta) = (parameters.delta(), parameters.eta());
    let kept = kept.saturating_sub(zeros);
    let bound = Fraction::from(Integer::from(bound));
    let lovasz = |i: usize| {
        let projection = &(&mu[i][i - 1] * &mu[i][i - 1]) * &lengths[i - 1];
        delta * &lengths[i - 1] <= &lengths[i] + &projection
    };
    let row_is_reduced = |i: usize| match i >= kept {
        true => lengths[i] > bound,
        false => mu[i].iter().all(|x| &x.abs() <= eta) && (i == 0 || lovasz(i)),
    };
    (0..lengths.len()).all(row_is_reduced)
}

/// Checks a reduction with its transformation: b = u a, |det u| = 1, and b reduced by the definition.
fn check_transform(a: &Matrix<Integer>, parameters: &Parameters) -> Matrix<Integer> {
    let (b, u) = lll_transform(a, parameters, &NONE).unwrap();
    let matrices = Matrices::new(ZZ);
    assert_eq!(matrices.multiply(&u, a, &NONE).unwrap(), b);
    assert_eq!(matrices.determinant(&u, &NONE).unwrap().abs(), Integer::ONE);
    assert!(slow_is_reduced(&rows_of(&b), parameters, b.rows(), 0));
    assert_eq!(lll(a, parameters, &NONE).unwrap().rows(), b.rows());
    b
}

fn rank(a: &Matrix<Integer>) -> usize {
    Matrices::new(ZZ).rank(a, &NONE).unwrap()
}

#[test]
fn small_bases_are_reduced() {
    let b = lll(&integers(2, 2, &[1, 0, 100, 1]), &Parameters::default(), &NONE).unwrap();
    assert_eq!(b, integers(2, 2, &[1, 0, 0, 1]));
    let b = lll(&integers(2, 3, &[1000, 1, 0, 1001, 0, 1]), &Parameters::default(), &NONE).unwrap();
    assert_eq!(b.row(0), integers(1, 3, &[1, -1, 1]).entries());
    for (rows, columns) in [(0, 0), (0, 3), (1, 0), (2, 0), (1, 1), (3, 1)] {
        let a = integers(rows, columns, &vec![0; rows * columns]);
        assert_eq!(lll(&a, &Parameters::default(), &NONE).unwrap(), a);
    }
    assert_eq!(
        lll(&integers(1, 1, &[-7]), &Parameters::default(), &NONE).unwrap(),
        integers(1, 1, &[-7])
    );
}

#[test]
fn random_bases_are_reduced() {
    let mut random = Random::new(1);
    for round in 0..300 {
        let (rows, columns) = (1 + round % 7, 1 + random.below(8));
        let bits = [1, 3, 10, 40, 62, 63, 64, 100, 300][random.below(9)];
        let a = random_matrix(&mut random, rows, columns, bits);
        let b = check_transform(&a, &Parameters::default());
        let zeros = rows_of(&b).iter().take_while(|row| row.iter().all(Integer::is_zero)).count();
        assert_eq!(zeros, rows - rank(&a), "{a:?}");
    }
}

#[test]
fn other_parameters_hold() {
    let mut random = Random::new(2);
    let fraction = |n, d| Fraction::new(n, d).unwrap();
    let choices = [(fraction(3, 4), fraction(1, 2)), (fraction(999, 1000), fraction(501, 1000))];
    for round in 0..100 {
        let (delta, eta) = choices[round % 2].clone();
        let parameters = Parameters::new(delta, eta).unwrap();
        let rows = 1 + random.below(6);
        let a = random_matrix(&mut random, rows, 6, 20);
        check_transform(&a, &parameters);
    }
}

#[test]
fn dependent_rows_give_zero_rows_first() {
    let mut random = Random::new(3);
    for _ in 0..100 {
        let (rank, rows, columns) = (1 + random.below(3), 2 + random.below(5), 1 + random.below(5));
        let left = random_matrix(&mut random, rows, rank, 4);
        let right = random_matrix(&mut random, rank, columns, 10);
        let a = Matrices::new(ZZ).multiply(&left, &right, &NONE).unwrap();
        let b = check_transform(&a, &Parameters::default());
        let zeros = rows_of(&b).iter().take_while(|row| row.iter().all(Integer::is_zero)).count();
        assert_eq!(zeros, rows - self::rank(&a));
    }
}

#[test]
fn long_entries_are_reduced_by_their_leading_bits_first() {
    let mut random = Random::new(4);
    for (rows, bits) in [(3, 400), (6, 1000), (10, 600), (4, 3000)] {
        let a = random_matrix(&mut random, rows, rows, bits);
        check_transform(&a, &Parameters::default());
    }
    // A knapsack: large numbers and the unit matrix.
    let size = 12;
    let mut entries = Vec::new();
    for i in 0..size {
        entries.push(random_integer(&mut random, 400).abs());
        entries.extend((0..size).map(|j| Integer::from(i64::from(i == j))));
    }
    check_transform(&Matrix::new(size, size + 1, entries).unwrap(), &Parameters::default());
}

#[test]
fn rows_of_very_different_lengths_are_reduced() {
    let mut random = Random::new(5);
    for _ in 0..50 {
        let mut a = random_matrix(&mut random, 4, 4, 30);
        for (i, x) in a.entries_mut().iter_mut().enumerate() {
            *x = &*x << (400 * (i / 4) + random.below(2) * 1200 * (i % 4));
        }
        check_transform(&a, &Parameters::default());
    }
}

/// Bases that are close to the bounds of the conditions, so that doubles can't decide and the exact
/// test has to.
#[test]
fn the_test_of_reducedness_agrees_with_the_definition() {
    let parameters = Parameters::default();
    let exact = [
        (vec![100, 0, 51, 100], true),
        (vec![100, 0, 52, 100], false),
        (vec![100, 0, -51, 100], true),
        (vec![100, 0, 0, 99], false),
        (vec![10, 0, 0, 10], true),
        (vec![10, 0, 5, 10], true),
        (vec![0, 0, 1, 0], true),
        (vec![1, 0, 0, 0], false),
        (vec![1, 0, 2, 0], false),
    ];
    for (entries, truth) in exact {
        let a = integers(2, 2, &entries);
        assert_eq!(is_reduced(&a, &parameters, &NONE), Ok(truth), "{entries:?}");
        assert_eq!(slow_is_reduced(&rows_of(&a), &parameters, 2, 0), truth, "{entries:?}");
    }
    // Here delta |b*_0|^2 = |b*_1|^2 exactly, for delta = 99/100, and then a little less.
    let equal = integers(2, 4, &[10, 0, 0, 0, 0, 7, 7, 1]);
    assert!(is_reduced(&equal, &parameters, &NONE).unwrap());
    let short = integers(2, 4, &[10, 0, 0, 0, 0, 7, 7, 0]);
    assert!(!is_reduced(&short, &parameters, &NONE).unwrap());
}

#[test]
fn random_tests_of_reducedness_agree_with_the_definition() {
    let mut random = Random::new(6);
    let parameters = Parameters::default();
    for round in 0..400 {
        let (rows, columns) = (1 + random.below(5), 1 + random.below(5));
        let bits = 1 + random.below(8);
        let mut a = random_matrix(&mut random, rows, columns, bits);
        if round % 2 == 0 {
            a = lll(&a, &parameters, &NONE).unwrap();
            let entries = a.entries_mut();
            let i = random.below(entries.len());
            entries[i] += Integer::from(random.below(3) as i64 - 1);
        }
        let truth = slow_is_reduced(&rows_of(&a), &parameters, rows, 0);
        assert_eq!(is_reduced(&a, &parameters, &NONE), Ok(truth), "{a:?}");
    }
}

/// Says whether the proof in doubles decided, and checks that it agrees with the exact test.
fn proofs_agree(rows: &[Vec<Integer>], claim: &Claim) -> Option<bool> {
    let proof = crate::proof::decide(rows, claim, &NONE).unwrap();
    if let Some(truth) = proof {
        assert_eq!(exact::is_reduced(rows, claim, &NONE), Ok(truth), "{rows:?}");
    }
    proof
}

#[test]
fn exact_and_double_proofs_agree() {
    let mut random = Random::new(7);
    let parameters = Parameters::default();
    let zero = Integer::ZERO;
    for _ in 0..300 {
        let (rows, columns) = (1 + random.below(6), 1 + random.below(6));
        let bits = 1 + random.below(100);
        let a = random_matrix(&mut random, rows, columns, bits);
        let b = rows_of(&lll(&a, &parameters, &NONE).unwrap());
        let zeros = b.iter().take_while(|row| row.iter().all(Integer::is_zero)).count();
        let claim = Claim::new(&parameters, rows - zeros, &zero);
        // The bases that the reduction finds are far enough from the bounds for doubles.
        assert_eq!(proofs_agree(&b[zeros..], &claim), Some(true));
        proofs_agree(&rows_of(&a), &claim);
    }
}

#[test]
fn the_exact_reduction_reduces() {
    let mut random = Random::new(8);
    let parameters = Parameters::default();
    for _ in 0..100 {
        let rows = 1 + random.below(6);
        let (columns, bits) = (rows + random.below(3), 1 + random.below(60));
        let a = random_matrix(&mut random, rows, columns, bits);
        if rank(&a) < rows {
            continue;
        }
        let mut basis = Basis { rows: rows_of(&a), transform: Some(rows_of(&identity(rows))) };
        let kept = exact::reduce(&mut basis, parameters.delta(), None, &NONE).unwrap();
        assert_eq!(kept, rows);
        assert!(slow_is_reduced(
            &basis.rows,
            &Parameters::new(parameters.delta().clone(), half()).unwrap(),
            rows,
            0
        ));
        let u = Matrix::from_rows(basis.transform.unwrap()).unwrap();
        assert_eq!(
            Matrices::new(ZZ).multiply(&u, &a, &NONE).unwrap(),
            Matrix::from_rows(basis.rows).unwrap()
        );
    }
}

fn identity(size: usize) -> Matrix<Integer> {
    Matrices::new(ZZ).identity(size).unwrap()
}

fn half() -> Fraction {
    Fraction::new(1, 2).unwrap()
}

#[test]
fn removal_leaves_out_long_rows_at_the_end() {
    let parameters = Parameters::default();
    let a = integers(3, 3, &[1, 0, 0, 0, 100, 0, 0, 0, 10]);
    let (b, kept) = lll_with_removal(&a, &Integer::from(100), &parameters, &NONE).unwrap();
    assert_eq!((b.row(0), kept), (integers(1, 3, &[1, 0, 0]).entries(), 2));
    let mut random = Random::new(9);
    for _ in 0..200 {
        let (rows, columns) = (1 + random.below(6), 1 + random.below(6));
        let bits = 1 + random.below(12);
        let a = random_matrix(&mut random, rows, columns, bits);
        let bound = 1 << random.below(14);
        let (b, kept) = lll_with_removal(&a, &Integer::from(bound), &parameters, &NONE).unwrap();
        assert!(slow_is_reduced(&rows_of(&b), &parameters, kept, bound), "{a:?} {bound}");
        assert!(
            is_reduced_with_removal(&b, &Integer::from(bound), kept, &parameters, &NONE).unwrap()
        );
        assert_eq!(
            Matrices::new(QQ).rank(&b.map(|x| Fraction::from(x.clone())), &NONE).unwrap(),
            rank(&a)
        );
    }
}

#[test]
fn parameters_are_checked() {
    let fraction = |n, d| Fraction::new(n, d).unwrap();
    assert!(Parameters::new(fraction(1, 4), half()).is_err());
    assert!(Parameters::new(fraction(1, 1), half()).is_err());
    assert!(Parameters::new(fraction(3, 4), fraction(49, 100)).is_err());
    assert!(Parameters::new(fraction(3, 4), fraction(87, 100)).is_err());
    assert!(Parameters::new(fraction(3, 4), fraction(86, 100)).is_ok());
    assert_eq!(Parameters::default().delta(), &fraction(99, 100));
    assert_eq!(Parameters::default().eta(), &fraction(51, 100));
}

#[test]
fn limits_stop_the_work() {
    let mut random = Random::new(10);
    let a = random_matrix(&mut random, 40, 40, 200);
    let limits = Limits::none().with_seconds(0.0).unwrap();
    assert_eq!(lll(&a, &Parameters::default(), &limits), Err(Error::Stopped(Stop::Time)));
    assert_eq!(is_reduced(&a, &Parameters::default(), &limits), Err(Error::Stopped(Stop::Time)));
}
