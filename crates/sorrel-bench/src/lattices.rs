//! Lattices.

use crate::question::Question;
use crate::run::Run;
use sorrel_base::Limits;
use sorrel_int::Integer;
use sorrel_lattice::{Parameters, hermite_form, is_reduced, lll, smith_form};
use sorrel_matrix::Matrix;

const NONE: Limits = Limits::none();

pub fn answer(question: &mut Question, run: &mut Run) -> bool {
    if !question.operation.starts_with("lattice_") {
        return false;
    }
    let shape: Vec<usize> = question.words(0).iter().map(|&x| x as usize).collect();
    let a = Matrix::new(shape[0], shape[1], question.integers(1)).unwrap();
    let mut form: Matrix<Integer> = a.clone();
    match question.operation.as_str() {
        "lattice_lll" => {
            // A reduced basis isn't unique. The Hermite form shows that the lattice is right.
            let parameters = Parameters::default();
            let mut basis = a.clone();
            run.time(|| basis = lll(&a, &parameters, &NONE).unwrap());
            run.put_number(u64::from(is_reduced(&basis, &parameters, &NONE).unwrap()));
            form = hermite_form(&basis, &NONE).unwrap();
        }
        "lattice_hermite" => run.time(|| form = hermite_form(&a, &NONE).unwrap()),
        "lattice_smith" => run.time(|| form = smith_form(&a, &NONE).unwrap()),
        _ => return false,
    }
    form.entries().iter().for_each(|x| run.put_integer(x));
    true
}
