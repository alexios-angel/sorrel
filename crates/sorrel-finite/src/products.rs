//! Products of polynomials whose coefficients are themselves polynomials modulo one of them.

use sorrel_base::{Limits, Result};
use sorrel_ring::Ring;

/// The product as one long product over the base field. Every coefficient gets as many places there as a
/// product of two of them needs, so that neighbours don't meet (Kronecker's substitution; von zur Gathen
/// and Gerhard, "Modern Computer Algebra", third edition, 2013, section on multiplication in R[x][y]).
///
/// `write` fills the places with the coefficients of an element, and `read` reduces what is there.
pub(crate) fn mul_side_by_side<F: Ring, E>(
    base: &F,
    degree: usize,
    [a, b]: [&[E]; 2],
    write: impl Fn(&E, &mut [F::Element]),
    read: impl Fn(&[F::Element]) -> Result<E>,
    limits: &Limits,
) -> Result<Vec<E>> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let places = (2 * degree).saturating_sub(1).max(1);
    let lay = |list: &[E]| {
        let mut long = vec![base.zero(); list.len() * places];
        list.iter().zip(long.chunks_exact_mut(places)).for_each(|(x, out)| write(x, out));
        long
    };
    let product = base.mul_polys(&lay(a), &lay(b), limits)?;
    product.chunks(places).take(a.len() + b.len() - 1).map(read).collect()
}

/// Compares products of parts of a list with those by columns.
#[cfg(test)]
pub(crate) fn check_products<R: Ring>(ring: &R, list: &[R::Element], sizes: &[(usize, usize)]) {
    let none = Limits::none();
    for &(m, n) in sizes {
        let (a, b) = (&list[..m], &list[list.len() - n..]);
        let slow = sorrel_ring::lists::mul_polys_by_columns(ring, a, b, &none);
        assert!(ring.mul_polys(a, b, &none) == slow, "a product of {m} and {n} coefficients");
    }
}
