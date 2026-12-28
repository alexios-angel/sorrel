//! Finite fields.

use crate::question::Question;
use crate::run::Run;
use sorrel_base::Limits;
use sorrel_finite::{PolyResiduesModF, SmallField};
use sorrel_poly::PolyRing;
use sorrel_ring::{PrimeField, Ring};

pub fn answer(question: &mut Question, run: &mut Run) -> bool {
    if !question.operation.starts_with("field_") {
        return false;
    }
    let ring = PolyRing::new(PrimeField::new(question.words(0)[0]).unwrap(), "a");
    let modulus = question.words(1);
    let [a, b] = [2, 3].map(|i| polynomials(&ring, modulus.len() - 1, &question.words(i)));
    let only_inverse = question.operation == "field_inverse";
    let out = if let Ok(field) = SmallField::with_modulus(ring.clone(), &modulus, &Limits::none()) {
        let [a, b] = [a, b].map(|list| list.iter().map(|f| field.element(f).unwrap()).collect());
        let out = compute(&field, only_inverse, a, b, run);
        out.into_iter().map(|a| field.polynomial(a)).collect()
    } else {
        // The question doesn't promise that the modulus has no factors.
        let ring = PolyResiduesModF::new(ring, &modulus, &Limits::none()).unwrap();
        compute(&ring, only_inverse, a, b, run)
    };
    for f in out {
        let coefficients = f.iter().copied().chain(std::iter::repeat(0));
        coefficients.take(modulus.len() - 1).for_each(|c| run.put_number(c));
    }
    true
}

/// Polynomials from their coefficients, one after the other.
fn polynomials(ring: &PolyRing<PrimeField>, size: usize, words: &[u64]) -> Vec<Vec<u64>> {
    words.chunks_exact(size).map(|f| ring.trim(f.to_vec())).collect()
}

/// All products of two elements, or the inverses of the first ones.
fn compute<R: Ring>(
    ring: &R,
    only_inverse: bool,
    mut a: Vec<R::Element>,
    b: Vec<R::Element>,
    run: &mut Run,
) -> Vec<R::Element> {
    let mut out = Vec::with_capacity(a.len());
    if only_inverse {
        a.iter_mut().filter(|a| ring.is_zero(a)).for_each(|a| *a = ring.one());
        run.time(|| {
            out.clear();
            out.extend(a.iter().map(|a| ring.inverse(a).unwrap()));
        });
    } else {
        run.time(|| {
            out.clear();
            out.extend(a.iter().zip(&b).map(|(a, b)| ring.mul(a, b)));
        });
    }
    out
}
