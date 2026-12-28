//! Compares the GPU with the processor. Without a GPU these tests say so, and check nothing.
#![deny(unsafe_code)]

use sorrel_base::{Error, Limits, Random, Stop};
use sorrel_matrix::{Matrices, Matrix};
use sorrel_opencl::{Gpu, OnGpu};
use sorrel_ring::{PrimeField, Ring, laws};
use std::sync::{Arc, OnceLock};

const NONE: Limits = Limits::none();
const P: u64 = 1_073_741_789;

/// The GPU, if there is one. The tests share it, as threads of a program would. A test without one
/// passes, and `./platforms` counts the lines that say so.
fn gpu() -> Option<Arc<Gpu>> {
    static GPU: OnceLock<Result<Arc<Gpu>, Error>> = OnceLock::new();
    let gpu = GPU.get_or_init(|| Gpu::new().map(Arc::new));
    gpu.clone().inspect_err(|error| println!("skipped, {error}")).ok()
}

fn on_gpu(p: u64) -> Option<OnGpu> {
    gpu().map(|gpu| OnGpu::new(PrimeField::new(p).unwrap(), gpu).unwrap())
}

fn numbers(random: &mut Random, count: usize, p: u64) -> Vec<u64> {
    (0..count).map(|_| random.word() % p).collect()
}

fn check(field: &OnGpu, shape: [usize; 3], entry: impl Fn(&mut Random, usize) -> Vec<u64>) {
    let mut random = Random::new(shape[1] as u64);
    let (a, b) = (entry(&mut random, shape[0] * shape[1]), entry(&mut random, shape[1] * shape[2]));
    let right = field.field().mul_matrices(shape, &a, &b, &NONE).unwrap();
    assert!(field.mul_matrices(shape, &a, &b, &NONE) == Ok(right), "{field:?} {shape:?}");
}

#[test]
fn products_are_those_of_the_processor() {
    // Random primes matter: a kernel that forgets a step can be right for the largest one.
    for p in [3, 5, 257, 65_537, 1_000_003, 1_073_701_693, P] {
        let Some(field) = on_gpu(p) else { return };
        for shape in [[256, 256, 256], [261, 300, 259], [1025, 130, 270], [300, 1111, 301]] {
            check(&field, shape, |random, count| numbers(random, count, p));
            check(&field, shape, |_, count| vec![p - 1; count]);
        }
    }
}

#[test]
fn many_pieces() {
    let Some(field) = on_gpu(P) else { return };
    check(&field, [2050, 1500, 1033], |random, count| numbers(random, count, P));
}

#[test]
fn matrices_use_the_products() {
    let Some(field) = on_gpu(P) else { return };
    let (ours, theirs) = (Matrices::new(field.clone()), Matrices::new(*field.field()));
    let mut random = Random::new(8);
    let mut matrix = |columns| Matrix::new(700, columns, numbers(&mut random, 700 * columns, P));
    let (a, b) = (matrix(700).unwrap(), matrix(3).unwrap());
    assert_eq!(ours.determinant(&a, &NONE), theirs.determinant(&a, &NONE));
    assert_eq!(ours.solve(&a, &b, &NONE), theirs.solve(&a, &b, &NONE));
    let inverse = ours.inverse(&a, &NONE).unwrap();
    assert_eq!(ours.multiply(&a, &inverse, &NONE), ours.identity(700));
    assert_eq!(ours.rank(&a, &NONE), Ok(700));
}

#[test]
fn it_is_the_same_field() {
    let Some(field) = on_gpu(P) else { return };
    laws::check(&field, &numbers(&mut Random::new(3), 9, P)).unwrap();
    assert_eq!(field, on_gpu(P).unwrap());
    assert_ne!(field, on_gpu(7).unwrap());
    let large = OnGpu::new(PrimeField::new(1_073_741_827).unwrap(), field.gpu().clone());
    assert!(matches!(large, Err(Error::Unsupported(_))));
}

#[test]
fn limits_and_wrong_shapes() {
    let Some(field) = on_gpu(P) else { return };
    let (shape, list) = ([512, 512, 512], vec![1; 512 * 512]);
    let small = NONE.with_bytes(5 << 20);
    assert_eq!(field.mul_matrices(shape, &list, &list, &small), Err(Error::Stopped(Stop::Memory)));
    let short = NONE.with_seconds(0.0).unwrap();
    assert_eq!(field.mul_matrices(shape, &list, &list, &short), Err(Error::Stopped(Stop::Time)));
    assert!(field.mul_matrices([512, 511, 512], &list, &list, &NONE).is_err());
    assert!(field.mul_matrices([usize::MAX, 0, 2], &[], &[], &NONE).is_err());
}

#[test]
fn threads_share_a_gpu() {
    let Some(field) = on_gpu(65_537) else { return };
    std::thread::scope(|scope| {
        for size in [256, 300, 350, 400] {
            let field = &field;
            let entry = |random: &mut Random, count| numbers(random, count, 65_537);
            scope.spawn(move || check(field, [size; 3], entry));
        }
    });
}
