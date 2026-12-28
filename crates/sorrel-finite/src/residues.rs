//! Polynomials modulo one of them, which are a field if that one has no factors.

use crate::modulus::{find_modulus, is_irreducible};
use crate::products::mul_side_by_side;
use sorrel_base::{Error, Limits, Result, unlimited};
use sorrel_int::Integer;
use sorrel_poly::{Coefficients, Poly, PolyDivisor, PolyRing, field_gcd, field_resultant};
use sorrel_ring::{Any, Domain, EuclideanDomain, Field, Kind, Prime, Ring, lists};
use std::marker::PhantomData;
use std::sync::Arc;

/// From this many coefficients on, a product of polynomials becomes a single one over the base field.
const SIDE_BY_SIDE: usize = 4;

/// The polynomials over a field modulo one of them. An element is a polynomial of a smaller degree.
#[derive(Clone, Debug)]
pub struct PolyResidues<F: Ring, K> {
    ring: PolyRing<F>,
    divisor: Arc<PolyDivisor<F>>,
    has_standard_modulus: bool,
    kind: PhantomData<K>,
}

/// The polynomials modulo any polynomial.
pub type PolyResiduesModF<F> = PolyResidues<F, Any>;
/// The polynomials modulo one that has no factors, which are a field.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_finite::ExtensionField;
/// use sorrel_ring::{PrimeField, Ring};
/// let base = PrimeField::new(1_000_003).unwrap();
/// let field = ExtensionField::new(base, 2, "a", &Limits::none()).unwrap();
/// let a = field.generator();
/// assert_eq!(field.mul(&a, &field.inverse(&a).unwrap()), field.one());
/// ```
pub type ExtensionField<F> = PolyResidues<F, Prime>;

impl<F: Field + Coefficients> PolyResidues<F, Any> {
    /// The polynomials in this ring modulo one of them, which may be any except 0.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_finite::PolyResiduesModF;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::{QQ, Ring};
    /// let polynomials = PolyRing::new(QQ, "i");
    /// let modulus = polynomials.from_integers([1, 0, 1]);
    /// let ring = PolyResiduesModF::new(polynomials, &modulus, &Limits::none()).unwrap();
    /// let i = ring.generator();
    /// assert_eq!(ring.text(&ring.mul(&i, &i)), "-1");
    /// ```
    pub fn new(ring: PolyRing<F>, modulus: &[F::Element], limits: &Limits) -> Result<Self> {
        PolyResidues::with_divisor(ring, modulus, limits)
    }
}

impl<F: Field + Coefficients> PolyResidues<F, Prime> {
    /// The field of this degree over another one. The modulus is always the same one for the same field.
    pub fn new(base: F, degree: usize, name: &str, limits: &Limits) -> Result<Self> {
        let ring = PolyRing::new(base, name);
        let modulus = find_modulus(&ring, degree, limits)?;
        let field = PolyResidues::with_divisor(ring, &modulus, limits)?;
        Ok(PolyResidues { has_standard_modulus: true, ..field })
    }

    /// The polynomials in this ring modulo one of them, which has to be free of factors.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_finite::ExtensionField;
    /// use sorrel_poly::PolyRing;
    /// use sorrel_ring::PrimeField;
    /// let ring = PolyRing::new(PrimeField::new(1_000_003).unwrap(), "i");
    /// assert!(ExtensionField::with_modulus(ring.clone(), &[1, 0, 1], &Limits::none()).is_ok());
    /// assert!(ExtensionField::with_modulus(ring, &[0, 0, 1], &Limits::none()).is_err());
    /// ```
    pub fn with_modulus(
        ring: PolyRing<F>,
        modulus: &[F::Element],
        limits: &Limits,
    ) -> Result<Self> {
        if !is_irreducible(&ring, modulus, limits)? {
            return Err(Error::invalid(format!("{} has factors", ring.text(&modulus.to_vec()))));
        }
        PolyResidues::with_divisor(ring, modulus, limits)
    }
}

impl<F: Field + Coefficients, K: Kind> PolyResidues<F, K> {
    fn with_divisor(ring: PolyRing<F>, modulus: &[F::Element], limits: &Limits) -> Result<Self> {
        let modulus = ring.trim(modulus.to_vec());
        let divisor = PolyDivisor::new(&ring, &modulus, 2 * modulus.len(), limits)?;
        let divisor = Arc::new(divisor);
        Ok(PolyResidues { ring, divisor, has_standard_modulus: false, kind: PhantomData })
    }

    /// Whether the modulus is the one that is found when only the degree is given.
    pub fn has_standard_modulus(&self) -> bool {
        self.has_standard_modulus
    }

    /// The degree of the modulus.
    pub fn degree(&self) -> usize {
        self.modulus().len() - 1
    }

    /// The polynomials whose remainders are the elements.
    pub fn ring(&self) -> &PolyRing<F> {
        &self.ring
    }

    /// The polynomial that is 0 here.
    pub fn modulus(&self) -> &[F::Element] {
        self.divisor.divisor()
    }

    /// The variable of the polynomials, as an element.
    pub fn generator(&self) -> Poly<F> {
        self.element(&self.ring.generator())
    }

    /// The element that a polynomial stands for.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_finite::ExtensionField;
    /// use sorrel_ring::PrimeField;
    /// let base = PrimeField::new(7).unwrap();
    /// let field = ExtensionField::new(base, 2, "a", &Limits::none()).unwrap();
    /// assert_eq!(field.element(field.modulus()), []);
    /// ```
    pub fn element(&self, f: &[F::Element]) -> Poly<F> {
        unlimited(self.divisor.remainder(&self.ring, f, &Limits::none()))
    }
}

impl<F: Ring, K> PartialEq for PolyResidues<F, K> {
    fn eq(&self, other: &Self) -> bool {
        self.ring == other.ring && self.divisor.divisor() == other.divisor.divisor()
    }
}

impl<F: Field + Coefficients, K: Kind> Ring for PolyResidues<F, K> {
    type Element = Poly<F>;

    fn zero(&self) -> Poly<F> {
        Vec::new()
    }
    fn one(&self) -> Poly<F> {
        self.element(&self.ring.one())
    }
    fn integer(&self, n: &Integer) -> Poly<F> {
        self.element(&self.ring.integer(n))
    }
    fn is_zero(&self, a: &Poly<F>) -> bool {
        a.is_empty()
    }
    fn add(&self, a: &Poly<F>, b: &Poly<F>) -> Poly<F> {
        self.ring.add(a, b)
    }
    fn sub(&self, a: &Poly<F>, b: &Poly<F>) -> Poly<F> {
        self.ring.sub(a, b)
    }
    fn negate(&self, a: &Poly<F>) -> Poly<F> {
        self.ring.negate(a)
    }
    fn mul(&self, a: &Poly<F>, b: &Poly<F>) -> Poly<F> {
        self.element(&self.ring.mul(a, b))
    }
    fn divide(&self, a: &Poly<F>, b: &Poly<F>) -> Result<Poly<F>> {
        Ok(self.mul(a, &self.inverse(b)?))
    }
    fn inverse(&self, a: &Poly<F>) -> Result<Poly<F>> {
        if a.is_empty() && self.degree() > 0 {
            return Err(Error::DivisionByZero);
        }
        let modulus = self.modulus().to_vec();
        let [common, inverse, _] = self.ring.extended_gcd(a, &modulus, &Limits::none())?;
        if common.len() > 1 {
            let [a, f] = [a, &modulus].map(|f| self.ring.text(f));
            return Err(Error::NotInvertible(format!("{a} has no inverse modulo {f}")));
        }
        Ok(self.element(&inverse))
    }
    fn characteristic(&self) -> Integer {
        self.ring.characteristic()
    }
    fn size(&self) -> Integer {
        self.ring.base().size().power(self.degree() as u64)
    }
    fn text(&self, a: &Poly<F>) -> String {
        self.ring.text(a)
    }
    fn dot(&self, a: &[Poly<F>], b: &[Poly<F>]) -> Poly<F> {
        // One division for the whole sum is enough.
        let products = a.iter().zip(b).map(|(a, b)| self.ring.mul(a, b));
        self.element(&products.fold(Vec::new(), |sum, product| self.ring.add(&sum, &product)))
    }
    fn mul_polys(&self, a: &[Poly<F>], b: &[Poly<F>], limits: &Limits) -> Result<Vec<Poly<F>>> {
        if a.len().min(b.len()) < SIDE_BY_SIDE {
            return lists::mul_polys_by_columns(self, a, b, limits);
        }
        let write = |x: &Poly<F>, out: &mut [F::Element]| out[..x.len()].clone_from_slice(x);
        let read = |places: &[F::Element]| Ok(self.element(&self.ring.trim(places.to_vec())));
        mul_side_by_side(self.ring.base(), self.degree(), [a, b], write, read, limits)
    }
}

impl<F: Field + Coefficients> Domain for ExtensionField<F> {}
impl<F: Field + Coefficients> Field for ExtensionField<F> {}

impl<F: Field + Coefficients> Coefficients for ExtensionField<F> {
    fn gcd_polys(&self, a: &[Poly<F>], b: &[Poly<F>], limits: &Limits) -> Result<Vec<Poly<F>>> {
        field_gcd(self, a, b, limits)
    }
    fn resultant_polys(&self, a: &[Poly<F>], b: &[Poly<F>], limits: &Limits) -> Result<Poly<F>> {
        field_resultant(self, a, b, limits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::products::check_products;
    use sorrel_base::Random;
    use sorrel_ring::{LongPrimeField, PrimeField, QQ, laws};

    fn elements<F, K>(field: &PolyResidues<F, K>, count: usize) -> Vec<Poly<F>>
    where
        F: Field + Coefficients,
        K: Kind,
    {
        let mut random = Random::new(field.degree() as u64);
        let mut list = vec![field.zero(), field.one(), field.generator()];
        while list.len() < count {
            let size = random.below(field.degree() + 1);
            let numbers = (0..size).map(|_| Integer::from(random.word()).power(2));
            list.push(field.ring.from_integers(numbers.collect::<Vec<_>>()));
        }
        list
    }

    fn check<F: Field + Coefficients>(base: F, degree: usize) {
        let field = ExtensionField::new(base, degree, "a", &Limits::none()).unwrap();
        let elements = elements(&field, 8);
        laws::check(&field, &elements).unwrap();
        for a in &elements {
            // Every element is its own power to the size of the field (Fermat).
            let size = field.size();
            let bits = (0..size.bits()).rev();
            let power = bits.fold(field.one(), |power, i| {
                let square = field.mul(&power, &power);
                if size.bit(i) { field.mul(&square, a) } else { square }
            });
            assert_eq!(power, *a);
        }
    }

    #[test]
    fn is_a_field() {
        for p in [2, 3, 5, 1_073_741_789, 4_611_686_018_427_387_847] {
            for degree in [1, 2, 3, 6, 20] {
                check(PrimeField::new(p).unwrap(), degree);
            }
        }
        let p = Integer::from(2).power(127) - Integer::ONE;
        for degree in [1, 2, 5] {
            check(LongPrimeField::trusting(p.clone()).unwrap(), degree);
        }
    }

    #[test]
    fn long_polynomials_over_a_field() {
        for (p, degree) in [(2, 1), (2, 20), (7, 2), (7, 9), (1_073_741_789, 5)] {
            let base = PrimeField::new(p).unwrap();
            let field = ExtensionField::new(base, degree, "a", &Limits::none()).unwrap();
            let sizes = [(3, 40), (4, 4), (4, 40), (17, 23), (40, 40)];
            check_products(&field, &elements(&field, 40), &sizes);
        }
    }

    #[test]
    fn a_field_over_a_field() {
        let none = Limits::none();
        let base = ExtensionField::new(PrimeField::new(2).unwrap(), 2, "a", &none).unwrap();
        // Over the field with four elements, this one has a factor and its variant with `a` has none.
        let ring = PolyRing::new(base.clone(), "b");
        assert!(ExtensionField::with_modulus(ring.clone(), &vec![base.one(); 3], &none).is_err());
        let modulus = [base.generator(), base.one(), base.one()];
        let field = ExtensionField::with_modulus(ring, &modulus, &none).unwrap();
        assert_eq!(field.size(), Integer::from(16));
        laws::check(&field, &elements(&field, 6)).unwrap();
    }

    #[test]
    fn modulo_any_polynomial() {
        let none = Limits::none();
        let ring = PolyRing::new(PrimeField::new(5).unwrap(), "x");
        // (x - 1) (x - 2)^2, so x - 1 and x - 2 have no inverse, and x has one.
        let modulus = ring.from_integers([-4, 8, -5, 1]);
        let residues = PolyResiduesModF::new(ring.clone(), &modulus, &none).unwrap();
        laws::check(&residues, &elements(&residues, 10)).unwrap();
        assert!(residues.inverse(&ring.from_integers([-2, 1])).is_err());
        assert!(residues.inverse(&residues.generator()).is_ok());
        assert_eq!(residues.inverse(&Vec::new()), Err(Error::DivisionByZero));
        assert!(PolyResiduesModF::new(ring.clone(), &[], &none).is_err());

        // Modulo a constant, every polynomial is 0.
        let nothing = PolyResiduesModF::new(ring, &[3], &none).unwrap();
        assert_eq!((nothing.one(), nothing.size()), (Vec::new(), Integer::ONE));
        laws::check(&nothing, &[Vec::new()]).unwrap();

        let ring = PolyRing::new(QQ, "x");
        let modulus = ring.from_integers([-2, 0, 3]);
        let residues = PolyResiduesModF::new(ring, &modulus, &none).unwrap();
        laws::check(&residues, &elements(&residues, 6)).unwrap();
    }
}
