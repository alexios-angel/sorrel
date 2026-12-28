//! Division, term by term from the highest one down.

use crate::Multivariate;
use crate::packing::{Packed, Packing};
use crate::ring::{MPoly, MPolyRing};
use sorrel_base::{Error, Limits, Result};
use sorrel_ring::Ring;
use std::collections::BinaryHeap;
use std::collections::binary_heap::PeekMut;

/// How many products there are between two looks at the clock.
const AT_ONCE: usize = 1 << 12;

/// Two polynomials, such as a quotient and a remainder.
pub type Pair<E> = (MPoly<E>, MPoly<E>);

/// The quotients by several divisors, and the remainder.
pub type Quotients<E> = (Vec<MPoly<E>>, MPoly<E>);

/// What happens to terms that no divisor divides.
#[derive(Clone, Debug)]
enum Rest {
    /// They are the remainder.
    Kept,
    /// They are an error, because the quotient has to be exact.
    Refused,
    /// The same, and so is a term of the quotient with a field that is larger than this.
    Bounded(Vec<u64>),
}

/// The largest fields of an exact quotient over a domain, from those of both polynomials. They are exactly
/// the differences, because the terms with the largest field can't vanish from a product.
pub(crate) fn largest_quotient(of_a: &[u64], of_b: &[u64]) -> Result<Vec<u64>> {
    let differences = of_a.iter().zip(of_b).map(|(a, b)| a.checked_sub(*b));
    differences.collect::<Option<_>>().ok_or_else(not_a_multiple)
}

/// The error for a quotient that doesn't exist.
pub(crate) fn not_a_multiple() -> Error {
    Error::NotInvertible("the first polynomial is not a multiple of the second".into())
}

impl<R: Multivariate> MPolyRing<R> {
    /// The polynomial whose product with `b` is `a`, or an error if there is none.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// let (sum, difference) = (ring.add(&x, &y), ring.sub(&x, &y));
    /// let product = ring.mul(&sum, &difference);
    /// assert_eq!(ring.divide_exactly(&product, &sum, &Limits::none()), Ok(difference));
    /// assert!(ring.divide_exactly(&x, &y, &Limits::none()).is_err());
    /// ```
    pub fn divide_exactly(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        if b.is_empty() {
            return Err(Error::DivisionByZero);
        }
        if a.is_empty() || self.is_one(b) {
            return Ok(a.clone());
        }
        R::divide_polys(self, a, b, limits)
    }

    /// A quotient and a remainder, no term of which is a multiple of the highest term of `b`.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// let square = ring.mul(&x, &x);
    /// let (quotient, rest) = ring.div_rem(&square, &ring.sub(&x, &y), &Limits::none()).unwrap();
    /// assert_eq!([quotient, rest].map(|f| ring.text(&f)), ["x + y", "y**2"]);
    /// ```
    pub fn div_rem(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        limits: &Limits,
    ) -> Result<Pair<R::Element>> {
        let (mut quotients, rest) = self.div_rem_by_all(a, std::slice::from_ref(b), limits)?;
        Ok((quotients.swap_remove(0), rest))
    }

    /// Quotients by several polynomials, and a remainder that has no term which is a multiple of the
    /// highest term of one of them. Each term is divided by the first polynomial that can do it.
    ///
    /// ```
    /// use sorrel_base::Limits;
    /// use sorrel_mpoly::{MPolyRing, Order};
    /// use sorrel_ring::{Ring, ZZ};
    /// let ring = MPolyRing::new(ZZ, ["x", "y"], Order::Lex).unwrap();
    /// let [x, y] = [0, 1].map(|i| ring.generator(i).unwrap());
    /// let f = ring.power(&ring.add(&x, &y), 2);
    /// let (quotients, rest) = ring.div_rem_by_all(&f, &[x, y], &Limits::none()).unwrap();
    /// assert_eq!([&quotients[0], &quotients[1]].map(|f| ring.text(f)), ["x + 2*y", "y"]);
    /// assert!(rest.is_empty());
    /// ```
    pub fn div_rem_by_all(
        &self,
        f: &MPoly<R::Element>,
        divisors: &[MPoly<R::Element>],
        limits: &Limits,
    ) -> Result<Quotients<R::Element>> {
        if divisors.iter().any(MPoly::is_empty) {
            return Err(Error::DivisionByZero);
        }
        self.divide_by_heap(f, divisors, Rest::Kept, limits)
    }

    /// The exact quotient by the way that is right for every ring.
    pub(crate) fn divide_only_by_heap(
        &self,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
        limits: &Limits,
    ) -> Result<MPoly<R::Element>> {
        let rest = if R::IS_DOMAIN {
            let [of_a, of_b] = [a, b].map(|f| self.packing_of(f).largest(&f.monomials));
            Rest::Bounded(largest_quotient(&of_a, &of_b)?)
        } else {
            Rest::Refused
        };
        Ok(self.divide_by_heap(a, std::slice::from_ref(b), rest, limits)?.0.swap_remove(0))
    }

    /// Division with a heap of all products that still have to be subtracted (Johnson, "Sparse polynomial
    /// arithmetic", 1974; Monagan and Pearce, "Polynomial division using dynamic arrays, heaps, and packed
    /// exponent vectors", 2007). When the quotient has to be exact, any remainder is an error.
    fn divide_by_heap(
        &self,
        f: &MPoly<R::Element>,
        divisors: &[MPoly<R::Element>],
        rest: Rest,
        limits: &Limits,
    ) -> Result<Quotients<R::Element>> {
        let words = divisors.iter().map(|g| g.words).fold(f.words, usize::max);
        let mut packing = Packing::with_words(self.fields(), words);
        loop {
            // In the order lex, a remainder can have larger exponents than both polynomials.
            let done = match packing.words() {
                1 => self.try_to_divide::<u64>(f, divisors, packing, &rest, limits)?,
                2 => self.try_to_divide::<u128>(f, divisors, packing, &rest, limits)?,
                _ => self.try_to_divide::<Vec<u64>>(f, divisors, packing, &rest, limits)?,
            };
            match done {
                Some(done) => return Ok(done),
                None => packing = packing.wider()?,
            }
        }
    }

    /// Divides in one packing, or gives nothing if that has no room for a monomial.
    fn try_to_divide<K: Packed>(
        &self,
        f: &MPoly<R::Element>,
        divisors: &[MPoly<R::Element>],
        packing: Packing,
        rest: &Rest,
        limits: &Limits,
    ) -> Result<Option<Quotients<R::Element>>> {
        let keys = |f: &MPoly<R::Element>| -> Vec<K> {
            self.repacked(f, &packing).chunks_exact(packing.words()).map(K::read).collect()
        };
        let divisor = |g| Divisor {
            keys: keys(g),
            coefficients: &g.coefficients,
            inverse: self.base().inverse(&g.coefficients[0]).ok(),
            quotient: (Vec::new(), Vec::new()),
        };
        let most = |fields: &[u64]| {
            let mut words = Vec::new();
            packing.pack(fields, &mut words);
            K::read(&words)
        };
        let mut division = Division {
            ring: self,
            packing,
            limits,
            is_exact: !matches!(rest, Rest::Kept),
            most: if let Rest::Bounded(fields) = rest { Some(most(fields)) } else { None },
            divisors: divisors.iter().map(divisor).collect(),
            rows: Vec::new(),
            heap: BinaryHeap::new(),
            has_room: true,
            products: 0,
        };
        let Some(rest) = division.run(keys(f), &f.coefficients)? else { return Ok(None) };
        let assemble = |(keys, coefficients): (Vec<K>, _)| {
            let mut monomials = Vec::with_capacity(keys.len() * packing.words());
            keys.iter().for_each(|key| key.write(&mut monomials));
            self.assemble(packing, monomials, coefficients)
        };
        let quotients = division.divisors.into_iter().map(|divisor| assemble(divisor.quotient));
        Ok(Some((quotients.collect::<Result<_>>()?, assemble(rest)?)))
    }
}

/// The keys and the coefficients of some terms.
type Parts<K, E> = (Vec<K>, Vec<E>);

struct Divisor<'a, K, E> {
    keys: Vec<K>,
    coefficients: &'a [E],
    /// The inverse of the highest coefficient, if there is one.
    inverse: Option<E>,
    quotient: Parts<K, E>,
}

/// One term of a quotient, times its divisor.
struct Row<K, E> {
    key: K,
    /// The coefficient of the term with the other sign.
    minus: E,
    divisor: usize,
    /// The term of the divisor whose product comes next.
    next: usize,
}

/// A division that is under way.
struct Division<'a, K, R: Ring> {
    ring: &'a MPolyRing<R>,
    packing: Packing,
    limits: &'a Limits,
    /// Whether a remainder is an error.
    is_exact: bool,
    /// The largest fields that a quotient can have, if they are known.
    most: Option<K>,
    divisors: Vec<Divisor<'a, K, R::Element>>,
    rows: Vec<Row<K, R::Element>>,
    /// The monomial of the next product of each row that isn't finished, and the row.
    heap: BinaryHeap<(K, usize)>,
    /// Whether all monomials so far had room in the packing.
    has_room: bool,
    /// How many products have been subtracted.
    products: usize,
}

impl<K: Packed, R: Multivariate> Division<'_, K, R> {
    /// Gives the remainder, or nothing if a monomial had no room.
    fn run(
        &mut self,
        keys: Vec<K>,
        coefficients: &[R::Element],
    ) -> Result<Option<Parts<K, R::Element>>> {
        let mut rest = (Vec::new(), Vec::new());
        let mut terms = keys.into_iter().zip(coefficients).peekable();
        loop {
            let next = terms.peek().map(|(key, _)| key).max(self.heap.peek().map(|(key, _)| key));
            let Some(key) = next.cloned() else { return Ok(Some(rest)) };
            let term = terms.next_if(|term| term.0 == key);
            let mut sum = term.map_or_else(|| self.ring.base().zero(), |(_, c)| c.clone());
            self.subtract(&key, &mut sum)?;
            if self.ring.base().is_zero(&sum) || self.divide(&key, &sum)? {
                if self.has_room { continue } else { return Ok(None) }
            }
            if self.is_exact {
                return Err(not_a_multiple());
            }
            rest.0.push(key);
            rest.1.push(sum);
        }
    }

    /// Subtracts all products with this monomial.
    fn subtract(&mut self, key: &K, sum: &mut R::Element) -> Result<()> {
        let base = self.ring.base();
        while let Some(mut highest) = self.heap.peek_mut()
            && highest.0 == *key
        {
            let row = &mut self.rows[highest.1];
            let divisor = &self.divisors[row.divisor];
            let factor = &divisor.coefficients[row.next];
            base.add_to(sum, &base.mul_within(&row.minus, factor, self.limits)?);
            row.next += 1;
            if let Some(next) = divisor.keys.get(row.next) {
                highest.0 = row.key.times(next);
                self.has_room &= !highest.0.is_too_large(self.packing.guard);
            } else {
                PeekMut::pop(highest);
            }
            self.products += 1;
            if self.products.is_multiple_of(AT_ONCE) {
                self.limits.check()?;
            }
        }
        Ok(())
    }

    /// Divides a term by the first divisor that can do it, and says whether there is one.
    fn divide(&mut self, key: &K, sum: &R::Element) -> Result<bool> {
        for (place, divisor) in self.divisors.iter_mut().enumerate() {
            let Some(key) = key.over(&divisor.keys[0], self.packing.guard) else { continue };
            if !self.ring.is_monomial(&self.packing, &key) {
                continue;
            }
            if self.most.as_ref().is_some_and(|most| most.over(&key, self.packing.guard).is_none())
            {
                return Err(not_a_multiple());
            }
            let base = self.ring.base();
            let number = match &divisor.inverse {
                Some(inverse) => Some(base.mul_within(sum, inverse, self.limits)?),
                None => base.quotient(sum, &divisor.coefficients[0], self.limits)?,
            };
            let Some(number) = number else { continue };
            if let Some(second) = divisor.keys.get(1) {
                let next = key.times(second);
                self.has_room &= !next.is_too_large(self.packing.guard);
                self.heap.push((next, self.rows.len()));
            }
            let minus = base.negate(&number);
            self.rows.push(Row { key: key.clone(), minus, divisor: place, next: 1 });
            divisor.quotient.0.push(key);
            divisor.quotient.1.push(number);
            return Ok(true);
        }
        Ok(false)
    }
}
