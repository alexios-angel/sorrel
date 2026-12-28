//! The orders of monomials.

/// Which of two monomials is the higher one.
///
/// ```
/// use sorrel_mpoly::{MPolyRing, Order};
/// use sorrel_ring::{Ring, ZZ};
/// let text = |order| {
///     let ring = MPolyRing::new(ZZ, ["x", "y", "z"], order).unwrap();
///     let terms = [[2, 0, 0], [1, 0, 1], [0, 2, 0], [0, 0, 3]].map(|e| (e, 1.into()));
///     ring.text(&ring.from_terms(terms).unwrap())
/// };
/// assert_eq!(text(Order::Lex), "x**2 + x*z + y**2 + z**3");
/// assert_eq!(text(Order::Grlex), "z**3 + x**2 + x*z + y**2");
/// assert_eq!(text(Order::Grevlex), "z**3 + x**2 + y**2 + x*z");
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Order {
    /// The power of the first variable decides, then that of the second one, as in a dictionary.
    #[default]
    Lex,
    /// The total degree decides, and after that [`Order::Lex`].
    Grlex,
    /// The total degree decides, and after that the lower power of the last variable makes the higher
    /// monomial, then that of the last but one.
    Grevlex,
}

impl Order {
    /// Turns the exponents of a monomial into the fields that are compared, the most important one first.
    ///
    /// There are as many fields as variables, and the fields of a product are the sums of the fields of
    /// its factors. A sum that doesn't fit becomes the largest word, which is too large for every use.
    pub(crate) fn to_fields(self, exponents: &mut [u64]) {
        match (self, exponents) {
            (Order::Lex, _) | (_, []) => {}
            // The last exponent is what is missing from the degree, so it needs no field.
            (Order::Grlex, exponents) => {
                let degree = total(exponents);
                exponents.rotate_right(1);
                exponents[0] = degree;
            }
            // The degree in the first k variables is higher when less is left for the others.
            (Order::Grevlex, exponents) => {
                for i in 1..exponents.len() {
                    exponents[i] = exponents[i].saturating_add(exponents[i - 1]);
                }
                exponents.reverse();
            }
        }
    }

    /// Turns fields back into exponents.
    pub(crate) fn to_exponents(self, fields: &mut [u64]) {
        match (self, fields) {
            (Order::Lex, _) | (_, []) => {}
            (Order::Grlex, fields) => {
                fields[0] -= fields[1..].iter().sum::<u64>();
                fields.rotate_left(1);
            }
            (Order::Grevlex, fields) => {
                fields.reverse();
                for i in (1..fields.len()).rev() {
                    fields[i] -= fields[i - 1];
                }
            }
        }
    }

    /// Whether these fields belong to a monomial. The difference of two monomials may not.
    pub(crate) fn is_monomial(self, fields: &[u64]) -> bool {
        match (self, fields) {
            (Order::Lex, _) | (_, []) => true,
            (Order::Grlex, [degree, others @ ..]) => total(others) <= *degree,
            (Order::Grevlex, fields) => fields.is_sorted_by(|a, b| a >= b),
        }
    }
}

/// The sum, or the largest word if that is too small.
pub(crate) fn total(exponents: &[u64]) -> u64 {
    exponents.iter().fold(0, |sum, &e| sum.saturating_add(e))
}
