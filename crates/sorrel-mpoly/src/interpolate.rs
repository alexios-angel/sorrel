//! Polynomials from their values.

use sorrel_ring::Field;

/// Replaces all numbers by their inverses with a single division, or says no when one of them is 0
/// (Montgomery, "Speeding the Pollard and elliptic curve methods of factorization", 1987).
pub(crate) fn invert_all<F: Field>(field: &F, numbers: &mut [F::Element]) -> bool {
    let mut product = field.one();
    let mut before = Vec::with_capacity(numbers.len());
    for number in numbers.iter() {
        before.push(product.clone());
        product = field.mul(&product, number);
    }
    let Ok(mut inverse) = field.inverse(&product) else { return false };
    for (number, before) in numbers.iter_mut().zip(before).rev() {
        let next = field.mul(&inverse, number);
        *number = field.mul(&inverse, &before);
        inverse = next;
    }
    true
}

/// The numbers c for which the sum of all `c[i] * nodes[i]^(j + 1)` is `sums[j]` for each j. They come as
/// fractions, because inverses are faster when there are many of them.
///
/// The product of all z - node without one of its factors is zero at all other nodes. Its coefficients
/// are the factors that take everything but one c out of the sums (Kaltofen and Lakshman, "Improved
/// sparse multivariate polynomial interpolation algorithms", 1988).
pub(crate) fn numbers_from_sums<F: Field>(
    field: &F,
    nodes: &[F::Element],
    sums: &[F::Element],
) -> Vec<[F::Element; 2]> {
    let mut product = vec![field.one()];
    for node in nodes {
        let minus = field.negate(node);
        product.push(field.one());
        for i in (0..product.len() - 1).rev() {
            let below = if i == 0 { field.zero() } else { product[i - 1].clone() };
            product[i] = field.add(&below, &field.mul(&product[i], &minus));
        }
    }
    let number = |node: &F::Element| {
        let mut quotient = field.one();
        let (mut value, mut sum) = (field.one(), sums[nodes.len() - 1].clone());
        for j in (1..nodes.len()).rev() {
            quotient = field.add(&product[j], &field.mul(&quotient, node));
            value = field.add(&field.mul(&value, node), &quotient);
            field.add_product(&mut sum, &quotient, &sums[j - 1]);
        }
        [sum, field.mul(&value, node)]
    };
    nodes.iter().map(number).collect()
}

/// Polynomials in one variable of which more and more values become known (Newton's interpolation).
pub(crate) struct Newton<E> {
    pub points: Vec<E>,
    /// For each polynomial its coefficients for the products 1, z - points[0],
    /// (z - points[0]) (z - points[1]), and so on.
    lists: Vec<Vec<E>>,
}

impl<E: Clone> Newton<E> {
    /// The constant polynomials with these values.
    pub fn new(point: E, values: Vec<E>) -> Newton<E> {
        Newton { points: vec![point], lists: values.into_iter().map(|value| vec![value]).collect() }
    }

    /// Adds the values at a new point, and says whether one of them was a surprise.
    pub fn add<F: Field<Element = E>>(&mut self, field: &F, point: E, values: &[E]) -> bool {
        let steps: Vec<E> = self.points.iter().map(|other| field.sub(&point, other)).collect();
        let product = steps.iter().fold(field.one(), |product, step| field.mul(&product, step));
        // The points are all different, so there is an inverse.
        let inverse = field.inverse(&product).unwrap_or_else(|_| field.zero());
        let mut has_changed = false;
        for (list, value) in self.lists.iter_mut().zip(values) {
            let parts = list.iter().zip(&steps).rev();
            let guess = parts.fold(field.zero(), |sum, (c, step)| {
                let mut next = c.clone();
                field.add_product(&mut next, &sum, step);
                next
            });
            let next = field.mul(&field.sub(value, &guess), &inverse);
            has_changed |= !field.is_zero(&next);
            list.push(next);
        }
        self.points.push(point);
        has_changed
    }

    /// The coefficients of each polynomial, from the constant on.
    pub fn finish<F: Field<Element = E>>(self, field: &F) -> Vec<Vec<E>> {
        let minus: Vec<E> = self.points.iter().map(|point| field.negate(point)).collect();
        self.lists.into_iter().map(|list| expand(field, &minus, list)).collect()
    }
}

/// The coefficients of a polynomial that is given for the products 1, z + minus[0],
/// (z + minus[0]) (z + minus[1]), and so on.
fn expand<F: Field>(field: &F, minus: &[F::Element], list: Vec<F::Element>) -> Vec<F::Element> {
    let mut out = list;
    // From behind, each step multiplies everything after place k with z + minus[k].
    for k in (0..out.len().saturating_sub(1)).rev() {
        for i in k..out.len() - 1 {
            let above = out[i + 1].clone();
            field.add_product(&mut out[i], &above, &minus[k]);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_base::Random;
    use sorrel_ring::{PrimeField, Ring};

    #[test]
    fn inverses() {
        let field = PrimeField::new(101).unwrap();
        let mut numbers: Vec<u64> = (1..101).collect();
        assert!(invert_all(&field, &mut numbers));
        assert!((1..101).zip(&numbers).all(|(x, inverse)| x * inverse % 101 == 1));
        numbers[50] = 0;
        assert!(!invert_all(&field, &mut numbers));
        assert!(invert_all(&field, &mut []));
    }

    #[test]
    fn numbers_come_back_from_sums_of_powers() {
        let field = PrimeField::new(1_000_003).unwrap();
        let mut random = Random::new(1);
        for count in 1..9 {
            let nodes: Vec<u64> = (0..count).map(|i| 7 + 10 * i).collect();
            let numbers: Vec<u64> = nodes.iter().map(|_| random.below(1_000_003) as u64).collect();
            let powers = |j| nodes.iter().map(|&x| field.power(&x, j)).collect::<Vec<_>>();
            let sums: Vec<u64> = (1..=count).map(|j| field.dot(&numbers, &powers(j))).collect();
            let found = numbers_from_sums(&field, &nodes, &sums);
            let found: Vec<u64> = found.iter().map(|[a, b]| field.divide(a, b).unwrap()).collect();
            assert_eq!(found, numbers);
        }
    }

    #[test]
    fn polynomials_come_back_from_values() {
        let field = PrimeField::new(97).unwrap();
        // 3 z^2 + 5 and 0
        let values = |z: u64| [(3 * z * z + 5) % 97, 0];
        let mut newton = Newton::new(4, values(4).to_vec());
        assert!(newton.add(&field, 9, &values(9)));
        assert!(newton.add(&field, 50, &values(50)));
        assert!(!newton.add(&field, 3, &values(3)));
        assert_eq!(newton.finish(&field), [vec![5, 0, 3, 0], vec![0, 0, 0, 0]]);
    }
}
