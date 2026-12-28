//! The search for a common divisor in one large field, by numbers in the places of variables.
//!
//! With numbers for all variables but the first one, a common divisor takes only Euclid's algorithm. The
//! polynomials in all variables come back from many such images. The first number for a variable shows
//! which monomials there are, and then only their coefficients have to be found for all other numbers
//! (Zippel, "Probabilistic algorithms for sparse polynomials", 1979). When nearly all monomials are there,
//! this turns into Brown's method ("On Euclid's algorithm and the computation of polynomial greatest common
//! divisors", 1971) by itself, because then it is faster to go on one variable after the other.

use crate::interpolate::{Newton, invert_all, numbers_from_sums};
use crate::tree::Tree;
use sorrel_base::{Error, Limits, Random};
use sorrel_finite::{ExtensionField, SmallField};
use sorrel_int::Integer;
use sorrel_poly::Coefficients;
use sorrel_ring::{Field, LongPrimeField, PrimeField, Ring};

/// About how long Euclid's algorithm takes for polynomials of these degrees, counted in products with a
/// factor in [`Points::advance`]. Modulo a prime with 62 bits, two polynomials of degree 4 took as long as
/// 220 of them, those of degree 14 as 650, and those of degree 60 as 4300. For low degrees that is mostly
/// the time for the inverses.
fn euclid(a: usize, b: usize) -> usize {
    a * b / 2 + 20 * (a + b) + 60
}

/// A field that can give numbers for variables.
pub trait Points: Field + Coefficients {
    /// Any element, all with about the same probability.
    fn random(&self, random: &mut Random) -> Self::Element;

    /// The same without 0.
    fn random_unit(&self, random: &mut Random) -> Self::Element {
        loop {
            let number = self.random(random);
            if !self.is_zero(&number) {
                return number;
            }
        }
    }

    /// Multiplies each number with its factor, and then adds it to the sum in its place. Neighbours often
    /// have the same place.
    fn advance(
        &self,
        numbers: &mut [Self::Element],
        factors: &[Self::Element],
        places: &[u32],
        sums: &mut [Self::Element],
    ) {
        for ((number, factor), &place) in numbers.iter_mut().zip(factors).zip(places) {
            *number = self.mul(number, factor);
            self.add_to(&mut sums[place as usize], number);
        }
    }
}

impl Points for PrimeField {
    fn random(&self, random: &mut Random) -> u64 {
        self.modulus().reduce(random.word())
    }
}

impl Points for LongPrimeField {
    fn random(&self, random: &mut Random) -> Integer {
        let bits = self.characteristic().bits();
        self.integer(&Integer::from_digits(false, &random.digits(bits / 64 + 1, 0)))
    }
}

impl Points for SmallField {
    fn random(&self, random: &mut Random) -> u16 {
        // Each number below the size stands for an element.
        random.below(self.size().to_usize().unwrap_or(1)) as u16
    }
}

impl<F: Points> Points for ExtensionField<F> {
    fn random(&self, random: &mut Random) -> Vec<F::Element> {
        let list = (0..self.degree()).map(|_| self.ring().base().random(random)).collect();
        self.ring().trim(list)
    }
}

/// Why a search has no answer.
#[derive(Debug)]
pub(crate) enum Miss {
    /// The common divisor has a lower degree in the first variable than it was thought to have.
    Lower(usize),
    /// A number was one of the few that change the answer, or the field is too small.
    Unlucky,
    /// A limit was reached.
    Stopped(Error),
}

impl From<Error> for Miss {
    fn from(error: Error) -> Miss {
        Miss::Stopped(error)
    }
}

/// The answer of a search.
pub(crate) type Found<T> = std::result::Result<T, Miss>;

/// For both polynomials and the factor, a number for each node of a level of its tree.
pub(crate) type Numbers<E> = [Vec<E>; 3];

/// The monomials of a common divisor, and how their coefficients are found in the shortest time.
#[derive(Clone, Debug)]
pub(crate) struct Support {
    pub tree: Tree,
    /// For each level the level where the next step ends, how many numbers that step needs, and how long
    /// the whole way down takes.
    steps: Vec<[usize; 3]>,
}

/// The search for a common divisor of two polynomials that has no factor without the first variable.
///
/// Images are only known up to a factor. So the search is for a multiple of the common divisor whose
/// highest coefficient, seen as a polynomial in the first variable, is known.
pub(crate) struct Search<'a, F: Field> {
    pub field: &'a F,
    /// The monomials of both polynomials, and those of the highest coefficient.
    pub trees: &'a [Tree; 3],
    /// The degree in the first variable.
    pub degree: usize,
    /// The largest exponents of the other variables, or numbers above them.
    pub bounds: &'a [usize],
    pub random: &'a mut Random,
    pub limits: &'a Limits,
}

impl<F: Points> Search<'_, F> {
    /// Finds the monomials and the coefficients of the multiple of the common divisor.
    pub fn discover(&mut self, numbers: &Numbers<F::Element>) -> Found<(Support, Vec<F::Element>)> {
        let last = self.trees[0].top();
        let points = (0..last).map(|_| self.point(&[])).collect::<Found<Vec<_>>>()?;
        // What is left with these numbers for no variable, for the last one, for the last two, and so on.
        let mut left = vec![numbers.clone()];
        for k in (1..=last).rev() {
            left.push(self.put(k, &left[last - k], &points[k - 1]));
        }
        let (mut support, mut values) = self.first_support(&left[last])?;
        for (k, point) in (1..=last).zip(points) {
            values = self.widen(&mut support, k, &left[last - k], Newton::new(point, values))?;
        }
        Ok((support, values))
    }

    /// Goes on from the polynomials in the first k variables to those in one more. `numbers` has numbers
    /// for all variables after that, and `newton` knows the values for one number.
    fn widen(
        &mut self,
        support: &mut Support,
        k: usize,
        numbers: &Numbers<F::Element>,
        mut newton: Newton<F::Element>,
    ) -> Found<Vec<F::Element>> {
        // When the polynomials so far have the right values at a new point, they are very probably the
        // answer. The proof comes at the end.
        while newton.points.len() <= self.bounds[k - 1] {
            let point = self.point(&newton.points)?;
            let values = self.known(k - 1, &self.put(k, numbers, &point), support)?;
            if !newton.add(self.field, point, &values) {
                break;
            }
        }
        let (mut nodes, mut coefficients) = (Vec::new(), Vec::new());
        for (parent, list) in newton.finish(self.field).into_iter().enumerate() {
            let terms = list.into_iter().enumerate().rev();
            for (e, c) in terms.filter(|(_, c)| !self.field.is_zero(c)) {
                nodes.push((parent, e));
                coefficients.push(c);
            }
        }
        support.tree.grow(nodes.into_iter());
        support.steps.push(self.best_step(k, support));
        Ok(coefficients)
    }

    /// The common divisor when there are numbers for all variables but the first.
    fn first_support(&self, numbers: &Numbers<F::Element>) -> Found<(Support, Vec<F::Element>)> {
        let mut tree = Tree::default();
        let terms = self.image(numbers)?.into_iter().enumerate().rev();
        let terms = terms.filter(|(_, c)| !self.field.is_zero(c));
        let (nodes, coefficients): (Vec<_>, Vec<_>) = terms.map(|(e, c)| ((0, e), c)).unzip();
        tree.grow(nodes.into_iter());
        let [a, b] = [0, 1].map(|i| self.trees[i].first().next().unwrap_or(0));
        let steps = vec![[0, 1, euclid(a, b)]];
        Ok((Support { tree, steps }, coefficients))
    }

    /// The step from level k that leads to the shortest way down.
    fn best_step(&self, k: usize, support: &Support) -> [usize; 3] {
        let terms: usize = self.trees.iter().map(|tree| tree.len(k)).sum();
        let ways = support.tree.crowds(k).into_iter().zip(&support.steps).enumerate();
        let ways = ways.map(|(to, (count, step))| {
            // Before the first number, all powers have to be computed.
            [to, count, (count + 2).saturating_mul(terms) + count.saturating_mul(step[2])]
        });
        ways.min_by_key(|step| step[2]).unwrap_or([0, 1, 0])
    }

    /// Finds the coefficients of the known monomials when `numbers` has numbers for all variables after
    /// the first k + 1.
    ///
    /// Each monomial gets a number, and the j-th powers of these numbers are the values of all monomials
    /// at one point. So the values of the polynomials at these points are sums of powers.
    pub fn known(
        &mut self,
        k: usize,
        numbers: &Numbers<F::Element>,
        support: &Support,
    ) -> Found<Vec<F::Element>> {
        if k == 0 {
            let image = self.image(numbers)?;
            let coefficients: Vec<_> = support.tree.first().map(|e| image[e].clone()).collect();
            let count =
                |list: &[F::Element]| list.iter().filter(|c| !self.field.is_zero(c)).count();
            // A monomial that was missing before means that the first number was unlucky.
            let is_right = count(&image) == count(&coefficients);
            return if is_right { Ok(coefficients) } else { Err(Miss::Unlucky) };
        }
        let [to, count, _] = support.steps[k];
        let points = (to..k).map(|_| self.point(&[])).collect::<Found<Vec<_>>>()?;
        let factors = [0, 1, 2].map(|i| self.factors(i, to, &points));
        let (mut numbers, mut values) = (numbers.clone(), Vec::with_capacity(count));
        for _ in 0..count {
            let sums = [0, 1, 2].map(|i| {
                let mut sums = vec![self.field.zero(); self.trees[i].len(to)];
                self.field.advance(&mut numbers[i], &factors[i].0, &factors[i].1, &mut sums);
                sums
            });
            values.push(self.known(to, &sums, support)?);
        }
        self.coefficients(support.tree.factors(self.field, to, &points), &values)
    }

    /// The coefficients that give these values. Each node has a number and belongs to a group, and
    /// `values[j]` has the sum of the coefficients of each group times the power j + 1 of these numbers.
    fn coefficients(
        &self,
        (nodes, groups): (Vec<F::Element>, Vec<u32>),
        values: &[Vec<F::Element>],
    ) -> Found<Vec<F::Element>> {
        let (mut above, mut below) = (Vec::new(), Vec::new());
        let mut start = 0;
        for group in groups.chunk_by(|a, b| a == b) {
            let place = group[0] as usize;
            let sums: Vec<_> =
                values[..group.len()].iter().map(|list| list[place].clone()).collect();
            let nodes = &nodes[start..start + group.len()];
            for [a, b] in numbers_from_sums(self.field, nodes, &sums) {
                above.push(a);
                below.push(b);
            }
            start += group.len();
        }
        // Two monomials with the same number can't be told apart.
        if !invert_all(self.field, &mut below) {
            return Err(Miss::Unlucky);
        }
        Ok(above.iter().zip(&below).map(|(a, b)| self.field.mul(a, b)).collect())
    }

    /// The common divisor when there are numbers for all variables but the first: its coefficients from the
    /// constant on.
    fn image(&self, numbers: &Numbers<F::Element>) -> Found<Vec<F::Element>> {
        self.limits.check()?;
        let is_zero = |i: usize| self.field.is_zero(&numbers[i][0]);
        // Without its highest coefficient, the image of the common divisor could have a lower degree.
        if is_zero(0) && is_zero(1) {
            return Err(Miss::Unlucky);
        }
        let [a, b] = [0, 1].map(|i| self.list(i, &numbers[i]));
        let mut common = self.field.gcd_polys(&a, &b, self.limits)?;
        if common.len() <= self.degree {
            return Err(Miss::Lower(common.len() - 1));
        }
        if common.len() > self.degree + 1 {
            return Err(Miss::Unlucky);
        }
        self.field.scale(&mut common, &numbers[2][0]);
        Ok(common)
    }

    /// A polynomial in the first variable by its coefficients from the constant on.
    fn list(&self, i: usize, numbers: &[F::Element]) -> Vec<F::Element> {
        let terms = || self.trees[i].first().zip(numbers).filter(|(_, c)| !self.field.is_zero(c));
        let mut list = vec![self.field.zero(); terms().next().map_or(0, |(e, _)| e + 1)];
        terms().for_each(|(e, c)| list[e].clone_from(c));
        list
    }

    /// Puts a number in the place of variable k.
    fn put(
        &self,
        k: usize,
        numbers: &Numbers<F::Element>,
        point: &F::Element,
    ) -> Numbers<F::Element> {
        [0, 1, 2].map(|i| {
            let (factors, places) = self.factors(i, k - 1, std::slice::from_ref(point));
            let mut sums = vec![self.field.zero(); self.trees[i].len(k - 1)];
            self.field.advance(&mut numbers[i].clone(), &factors, &places, &mut sums);
            sums
        })
    }

    fn factors(&self, i: usize, from: usize, points: &[F::Element]) -> (Vec<F::Element>, Vec<u32>) {
        self.trees[i].factors(self.field, from, points)
    }

    /// A random number that isn't 0 and not one of these.
    fn point(&mut self, others: &[F::Element]) -> Found<F::Element> {
        for _ in 0..64 {
            let point = self.field.random_unit(self.random);
            if !others.contains(&point) {
                return Ok(point);
            }
        }
        // Nearly all elements have been used up.
        Err(Miss::Unlucky)
    }
}
