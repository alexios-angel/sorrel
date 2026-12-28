//! Matrices.

use crate::question::Question;
use crate::run::Run;
use sorrel_base::Limits;
use sorrel_int::{Fraction, Integer};
use sorrel_matrix::{Matrices, Matrix};
use sorrel_opencl::{Gpu, OnGpu};
use sorrel_ring::{PrimeField, QQ, Ring, ZZ};
use std::sync::Arc;

const NONE: Limits = Limits::none();

pub fn answer(question: &mut Question, run: &mut Run) -> bool {
    match question.operation.as_str() {
        "modmat_mul" | "modmat_det" | "modmat_inverse" | "modmat_solve" => modulo(question, run),
        "modmat_mul_gpu" => return on_gpu(question, run),
        "intmat_mul" | "intmat_det" | "intmat_charpoly" => integers(question, run),
        "intmat_solve" | "ratmat_rref" => fractions(question, run),
        _ => return false,
    }
    true
}

/// The number of rows and columns. A square matrix has only one number.
fn shape(question: &mut Question, i: usize) -> [usize; 3] {
    let sizes: Vec<usize> = question.words(i).iter().map(|&x| x as usize).collect();
    [0, 1, 2].map(|k| sizes.get(k).copied().unwrap_or(sizes[0]))
}

fn modulo(question: &mut Question, run: &mut Run) {
    let ring = Matrices::new(PrimeField::new(question.words(0)[0]).unwrap());
    let [rows, middle, columns] = shape(question, 1);
    let a = Matrix::new(rows, middle, question.words(2)).unwrap();
    let mut c = ring.zero(0, 0).unwrap();
    match question.operation.as_str() {
        "modmat_mul" => {
            let b = Matrix::new(middle, columns, question.words(3)).unwrap();
            run.time(|| c = ring.multiply(&a, &b, &NONE).unwrap());
        }
        "modmat_inverse" => run.time(|| c = ring.inverse(&a, &NONE).unwrap()),
        "modmat_solve" => {
            let b = Matrix::new(rows, 1, question.words(3)).unwrap();
            run.time(|| c = ring.solve(&a, &b, &NONE).unwrap());
        }
        _ => {
            let mut determinant = 0;
            run.time(|| determinant = ring.determinant(&a, &NONE).unwrap());
            run.put_number(determinant);
        }
    }
    c.entries().iter().for_each(|&x| run.put_number(x));
}

/// Whether there is a GPU. Its program is compiled once, before the clock starts.
fn on_gpu(question: &mut Question, run: &mut Run) -> bool {
    let gpu = match Gpu::new() {
        Ok(gpu) => Arc::new(gpu),
        Err(error) => {
            eprintln!("{error}");
            return false;
        }
    };
    let ring = OnGpu::new(PrimeField::new(question.words(0)[0]).unwrap(), gpu).unwrap();
    let shape = shape(question, 1);
    let (a, b) = (question.words(2), question.words(3));
    let mut c = Vec::new();
    run.time(|| c = ring.mul_matrices(shape, &a, &b, &NONE).unwrap());
    c.iter().for_each(|&x| run.put_number(x));
    true
}

fn integers(question: &mut Question, run: &mut Run) {
    let ring = Matrices::new(ZZ);
    let [rows, middle, columns] = shape(question, 0);
    let a = Matrix::new(rows, middle, question.integers(1)).unwrap();
    let mut answer: Vec<Integer> = Vec::new();
    match question.operation.as_str() {
        "intmat_mul" => {
            let b = Matrix::new(middle, columns, question.integers(2)).unwrap();
            run.time(|| answer = ring.multiply(&a, &b, &NONE).unwrap().into_entries());
        }
        "intmat_det" => run.time(|| answer = vec![ring.determinant(&a, &NONE).unwrap()]),
        _ => {
            run.time(|| answer = ring.charpoly(&a, &NONE).unwrap());
            run.put_number(answer.len() as u64);
        }
    }
    answer.iter().for_each(|x| run.put_integer(x));
}

fn fractions(question: &mut Question, run: &mut Run) {
    let ring = Matrices::new(QQ);
    let [rows, columns, _] = shape(question, 0);
    let mut c = ring.zero(0, 0).unwrap();
    if question.operation == "ratmat_rref" {
        let a = Matrix::new(rows, columns, question.fractions(1)).unwrap();
        run.time(|| c = ring.echelon(&a, &NONE).unwrap().matrix);
    } else {
        let mut whole = |i: usize| question.integers(i).into_iter().map(Fraction::from).collect();
        let a = Matrix::new(rows, columns, whole(1)).unwrap();
        let b = Matrix::new(rows, 1, whole(2)).unwrap();
        run.time(|| c = ring.solve(&a, &b, &NONE).unwrap());
    }
    c.entries().iter().for_each(|x| run.put_fraction(x));
}
