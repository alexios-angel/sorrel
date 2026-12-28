//! Products and compositions modulo a polynomial.

use sorrel_base::{Limits, Result};
use sorrel_poly::{Poly, PolyDivisor, PolyRing};
use sorrel_ring::Ring;

/// `a * b` modulo the divisor.
pub(crate) fn mul_mod<R: Ring>(
    ring: &PolyRing<R>,
    divisor: &PolyDivisor<R>,
    a: &[R::Element],
    b: &[R::Element],
    limits: &Limits,
) -> Result<Poly<R>> {
    divisor.remainder(ring, &ring.multiply(a, b, limits)?, limits)
}

/// Appends the coefficients of `f` and as many zeros after them as make `width` in all.
fn append<R: Ring>(list: &mut Vec<R::Element>, f: &[R::Element], width: usize, base: &R) {
    list.extend_from_slice(&f[..f.len().min(width)]);
    list.resize(list.len() + width.saturating_sub(f.len()), base.zero());
}

/// The powers 1, h, ..., h^(m-1) of a polynomial modulo f as the rows of a matrix, and h^m. With them,
/// g(h) modulo f is one product of matrices and a few products modulo f: g is cut into pieces of m
/// coefficients, the matrix gives each piece at h, and Horner's rule in h^m joins them (Brent and Kung,
/// "Fast algorithms for manipulating formal power series", 1978).
pub(crate) struct Powers<R: Ring> {
    /// The powers below h^m, each with as many coefficients as the degree of f, one after the other.
    rows: Vec<R::Element>,
    count: usize,
    width: usize,
    /// h^m modulo f.
    step: Poly<R>,
}

impl<R: Ring> Powers<R> {
    /// The first `count` powers of `h` modulo the divisor. With m of them, a composition costs about
    /// m products modulo f once and deg(f) / m products for each polynomial composed.
    pub fn new(
        ring: &PolyRing<R>,
        divisor: &PolyDivisor<R>,
        h: &[R::Element],
        count: usize,
        limits: &Limits,
    ) -> Result<Powers<R>> {
        let width = divisor.divisor().len().saturating_sub(1);
        let count = count.clamp(1, width.max(1));
        let bytes = count.saturating_mul(width).saturating_mul(size_of::<R::Element>());
        let _room = limits.room(bytes)?;
        let h = divisor.remainder(ring, h, limits)?;
        let mut rows = Vec::with_capacity(count * width);
        let mut power = divisor.remainder(ring, &ring.one(), limits)?;
        for _ in 0..count {
            limits.check()?;
            append(&mut rows, &power, width, ring.base());
            power = mul_mod(ring, divisor, &power, &h, limits)?;
        }
        Ok(Powers { rows, count, width, step: power })
    }

    /// g(h) modulo the divisor, for each g of the list.
    pub fn compose(
        &self,
        ring: &PolyRing<R>,
        divisor: &PolyDivisor<R>,
        list: &[Poly<R>],
        limits: &Limits,
    ) -> Result<Vec<Poly<R>>> {
        if self.width == 0 {
            return Ok(vec![ring.zero(); list.len()]);
        }
        let pieces = list.iter().map(|g| g.len().div_ceil(self.count)).max().unwrap_or(0).max(1);
        let mut left = Vec::with_capacity(list.len() * pieces * self.count);
        for g in list {
            for piece in g.chunks(self.count).chain(std::iter::repeat(&[][..])).take(pieces) {
                append(&mut left, piece, self.count, ring.base());
            }
        }
        let shape = [list.len() * pieces, self.count, self.width];
        let values = ring.base().mul_matrices(shape, &left, &self.rows, limits)?;
        let each = values.chunks(pieces * self.width);
        each.map(|values| self.join(ring, divisor, values, limits)).collect()
    }

    /// The sum of the pieces times the powers of h^m, by Horner's rule.
    fn join(
        &self,
        ring: &PolyRing<R>,
        divisor: &PolyDivisor<R>,
        values: &[R::Element],
        limits: &Limits,
    ) -> Result<Poly<R>> {
        let mut pieces = values.chunks(self.width).rev();
        let mut sum = ring.trim(pieces.next().unwrap_or_default().to_vec());
        for piece in pieces {
            limits.check()?;
            sum = mul_mod(ring, divisor, &sum, &self.step, limits)?;
            sum = ring.add(&sum, &ring.trim(piece.to_vec()));
        }
        Ok(sum)
    }
}
