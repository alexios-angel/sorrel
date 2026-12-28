//! Division.

use crate::Multivariate;
use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Error, Limits, Result};

impl<R: Multivariate> MPolyRing<R> {
    /// The polynomial whose product with `b` is `a`.
    pub fn divide_exactly(
        &self,
        _: &MPoly<R::Element>,
        _: &MPoly<R::Element>,
        _: &Limits,
    ) -> Result<MPoly<R::Element>> {
        Err(Error::unsupported("division of polynomials in several variables"))
    }
}
