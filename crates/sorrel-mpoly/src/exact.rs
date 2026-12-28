//! Exact division in arrays, for polynomials with many of the monomials that they could have.
//!
//! This is a product of the quotient and the divisor, range by range, and the terms of the quotient are
//! found on the way: when the products of all terms so far have been subtracted, the highest number that is
//! left in the array is the next term times the highest term of the divisor.

use crate::divide::{largest_quotient, not_a_multiple};
use crate::multiply::Shape;
use crate::packing::Packing;
use crate::ranges::{CELLS, Cells, PER_ROW, Product, Terms, add_row};
use crate::ring::{MPoly, MPolyRing};
use crate::sums::{ResidueSums, Sums, WordSums};
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_ring::{Integers, PrimeField, Ring};

/// An array pays when it has at most so many cells for each term of the first polynomial. An empty cell
/// takes much less time than a term in a heap.
const CELLS_PER_TERM: u64 = 64;

/// What a complete sum says about the quotient.
pub(crate) enum Step<N> {
    /// It has no term here.
    Nothing,
    /// It has a term with this coefficient, but with the other sign.
    Minus(N),
    /// There is no quotient, because the divisor's highest coefficient doesn't divide this.
    NoMultiple,
    /// The coefficient is so long that later sums might get too long.
    TooLong,
}

/// How numbers are divided by the highest coefficient of a divisor.
pub(crate) trait Divider {
    type Sums: Sums;
    /// How products are added.
    fn sums(&self) -> &Self::Sums;
    /// A coefficient as a sum, if it is short enough.
    fn read(&self, number: &Element<Self>) -> Option<<Self::Sums as Sums>::Sum>;
    /// Divides a complete sum.
    fn divide(&self, sum: <Self::Sums as Sums>::Sum) -> Step<Number<Self>>;
}

type Element<D> = <<D as Divider>::Sums as Sums>::Element;
type Number<D> = <<D as Divider>::Sums as Sums>::Number;

/// Divides words that add up to at most 127 bits.
struct WordDivider {
    lead: i128,
    /// No sum gets too long when the coefficients of the quotient are at most this.
    most: u128,
}

impl Divider for WordDivider {
    type Sums = WordSums;

    fn sums(&self) -> &WordSums {
        &WordSums
    }
    fn read(&self, number: &Integer) -> Option<i128> {
        number.with_digits(|is_negative, digits| {
            let size = match *digits {
                [] => 0,
                [low] => i128::from(low),
                [low, high] if high >> 61 == 0 => i128::from(high) << 64 | i128::from(low),
                _ => return None,
            };
            Some(if is_negative { -size } else { size })
        })
    }
    fn divide(&self, sum: i128) -> Step<i64> {
        if sum == 0 {
            return Step::Nothing;
        }
        // Dividing takes long, and the highest coefficient is very often 1.
        let number = if self.lead == 1 { sum } else { sum / self.lead };
        if number * self.lead != sum {
            return Step::NoMultiple;
        }
        if number.unsigned_abs() > self.most { Step::TooLong } else { Step::Minus(-number as i64) }
    }
}

/// Divides residues modulo a prime number.
struct ResidueDivider<'a> {
    field: &'a PrimeField,
    sums: ResidueSums<'a>,
    /// The inverse of the highest coefficient, with the other sign.
    minus_inverse: u64,
}

impl<'a> Divider for ResidueDivider<'a> {
    type Sums = ResidueSums<'a>;

    fn sums(&self) -> &ResidueSums<'a> {
        &self.sums
    }
    fn read(&self, number: &u64) -> Option<u128> {
        Some((*number).into())
    }
    fn divide(&self, sum: u128) -> Step<u64> {
        match self.sums.finish(sum) {
            None => Step::Nothing,
            Some(number) => Step::Minus(self.field.mul(&number, &self.minus_inverse)),
        }
    }
}

/// What is known about a quotient over a domain before it is computed.
struct Bounds {
    /// How the monomials get their places in an array for the first polynomial.
    shape: Shape,
    cells: usize,
    /// How large each field of the quotient is at most.
    most: Vec<u64>,
}

impl Bounds {
    /// Gives nothing if an array doesn't pay.
    fn new<R: Ring>(
        ring: &MPolyRing<R>,
        a: &MPoly<R::Element>,
        b: &MPoly<R::Element>,
    ) -> Result<Option<Bounds>> {
        let [of_a, of_b] = [a, b].map(|f| ring.packing_of(f).largest(&f.monomials));
        let most = largest_quotient(&of_a, &of_b)?;
        let cells = of_a.iter().try_fold(1u64, |cells, n| cells.checked_mul(n + 1));
        let cells = cells.filter(|cells| cells / CELLS_PER_TERM <= a.len() as u64);
        let shape = Shape::Places(of_a.iter().map(|n| n + 1).collect());
        let cells = cells.and_then(|cells| usize::try_from(cells).ok());
        Ok(cells.map(|cells| Bounds { shape, cells, most }))
    }

    /// Whether a key belongs to a monomial that the quotient could have. Only then its products with the
    /// divisor have the right places.
    fn allow<R: Ring>(&self, ring: &MPolyRing<R>, key: u64) -> bool {
        let mut fields = vec![0; ring.fields()];
        self.shape.split(key.into(), &mut fields);
        let is_small = fields.iter().zip(&self.most).all(|(field, most)| field <= most);
        is_small && ring.order().is_monomial(&fields)
    }
}

/// A quotient that is being found.
struct Search<'a, R, D: Divider> {
    ring: &'a MPolyRing<R>,
    bounds: &'a Bounds,
    divider: &'a D,
    /// The highest key of the divisor, and its other terms.
    lead: u64,
    others: Terms<'a, u64, Number<D>>,
    table: Cells<<D::Sums as Sums>::Sum>,
    /// The terms so far, and how many products of each one have been added.
    keys: Vec<u64>,
    minus: Vec<Number<D>>,
    done: Vec<usize>,
    /// The terms before this one have no products left.
    finished: usize,
}

impl<R: Ring, D: Divider> Search<'_, R, D> {
    /// Finds all terms, range by range, and says whether all numbers were short enough.
    fn run(&mut self, a: Terms<u64, Element<D>>, limits: &Limits) -> Result<bool> {
        let width = self.table.cells.len();
        let mut terms = a.keys.iter().zip(a.numbers).peekable();
        for low in (0..self.bounds.cells.div_ceil(width)).rev().map(|i| i * width) {
            limits.check()?;
            self.table.low = low;
            while let Some((&key, number)) = terms.next_if(|(key, _)| **key >= low as u64) {
                let Some(sum) = self.divider.read(number) else { return Ok(false) };
                self.table.cells[key as usize - low] = sum;
            }
            self.add_known(low as u64)?;
            if !self.find(low as u64)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Adds the products of all terms so far that are in the range from this key on.
    fn add_known(&mut self, low: u64) -> Result<()> {
        let mut rows = self.keys.iter().zip(&self.minus).zip(&mut self.done).skip(self.finished);
        while let Some(((&key, &minus), done)) = rows.next()
            && add_row(self.divider.sums(), (key, minus), self.others, done, low, &mut self.table)?
        {
        }
        let count = self.others.keys.len();
        let rows = self.done[self.finished..].iter();
        self.finished += rows.take_while(|&&done| done == count).count();
        Ok(())
    }

    /// Finds the terms of the range from this key on, and says whether all numbers were short enough.
    fn find(&mut self, low: u64) -> Result<bool> {
        for place in (0..self.table.cells.len()).rev() {
            let zero = self.divider.sums().zero();
            match self.divider.divide(std::mem::replace(&mut self.table.cells[place], zero)) {
                Step::Nothing => {}
                Step::Minus(number) => self.add_term(low + place as u64, number, low)?,
                Step::NoMultiple => return Err(not_a_multiple()),
                Step::TooLong => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Adds a term whose product with the divisor's highest term has this key.
    fn add_term(&mut self, product: u64, minus: Number<D>, low: u64) -> Result<()> {
        let key = product.checked_sub(self.lead).filter(|&key| self.bounds.allow(self.ring, key));
        let key = key.ok_or_else(not_a_multiple)?;
        let mut done = 0;
        let term = (key, minus);
        add_row(self.divider.sums(), term, self.others, &mut done, low, &mut self.table)?;
        self.keys.push(key);
        self.minus.push(minus);
        self.done.push(done);
        Ok(())
    }
}

/// The keys of the quotient, and its coefficients with the other sign. Gives nothing when a number is too
/// long.
fn divide<R: Ring, D: Divider>(
    (ring, bounds, divider): (&MPolyRing<R>, &Bounds, &D),
    a: Terms<u64, Element<D>>,
    b: Terms<u64, Number<D>>,
    limits: &Limits,
) -> Result<Option<Product<u64, Number<D>>>> {
    let extent = (b.keys[0] - b.keys[b.keys.len() - 1]) as usize;
    let width = CELLS.max(PER_ROW * (extent / b.keys.len())).min(bounds.cells);
    let _room = limits.room(width.saturating_mul(size_of::<<D::Sums as Sums>::Sum>()))?;
    let mut search = Search {
        ring,
        bounds,
        divider,
        lead: b.keys[0],
        others: Terms { keys: &b.keys[1..], numbers: &b.numbers[1..] },
        table: Cells { low: 0, cells: vec![divider.sums().zero(); width] },
        keys: Vec::new(),
        minus: Vec::new(),
        done: Vec::new(),
        finished: 0,
    };
    Ok(search.run(a, limits)?.then_some((search.keys, search.minus)))
}

/// The quotient of two polynomials over a domain, if an array pays and all numbers are short. The numbers
/// are the coefficients of `b`, and `plus` makes a coefficient of a number with the other sign.
fn quotient<R: Ring, D: Divider<Sums: Sums<Element = R::Element>>>(
    ring: &MPolyRing<R>,
    divider: &D,
    [a, b]: [&MPoly<R::Element>; 2],
    numbers: &[Number<D>],
    plus: impl Fn(Number<D>) -> R::Element,
    limits: &Limits,
) -> Result<Option<MPoly<R::Element>>> {
    let Some(bounds) = Bounds::new(ring, a, b)? else { return Ok(None) };
    let keys = [a, b].map(|f| bounds.shape.keys(&ring.packing_of(f), &f.monomials));
    let a = Terms { keys: &keys[0], numbers: &a.coefficients };
    let b = Terms { keys: &keys[1], numbers };
    let Some((keys, minus)) = divide((ring, &bounds, divider), a, b, limits)? else {
        return Ok(None);
    };
    let packing = Packing::for_number(ring.fields(), bounds.most.iter().fold(0, |all, n| all | n))?;
    let monomials = bounds.shape.monomials(&packing, &keys);
    ring.assemble(packing, monomials, minus.into_iter().map(plus).collect()).map(Some)
}

/// The quotient of two polynomials with integers as coefficients, if an array pays.
pub(crate) fn quotient_of_integers(
    ring: &MPolyRing<Integers>,
    a: &MPoly<Integer>,
    b: &MPoly<Integer>,
    limits: &Limits,
) -> Result<Option<MPoly<Integer>>> {
    let numbers: Option<Vec<i64>> = b.coefficients.iter().map(Integer::to_i64).collect();
    let Some(numbers) = numbers else { return Ok(None) };
    // The coefficients of `a` stay below 2^125, and so do the sums of all products for one monomial.
    let longest = b.coefficients.iter().map(Integer::bits).max().unwrap_or(0);
    let used = longest + (usize::BITS - b.len().leading_zeros()) as usize;
    let most = 1 << 125usize.saturating_sub(used).min(62);
    let divider = WordDivider { lead: numbers[0].into(), most };
    quotient(ring, &divider, [a, b], &numbers, |minus| (-minus).into(), limits)
}

/// The quotient of two polynomials modulo a prime number, if an array pays.
pub(crate) fn quotient_of_residues(
    ring: &MPolyRing<PrimeField>,
    a: &MPoly<u64>,
    b: &MPoly<u64>,
    limits: &Limits,
) -> Result<Option<MPoly<u64>>> {
    let field = ring.base();
    let minus_inverse = field.negate(&field.inverse(&b.coefficients[0])?);
    let divider = ResidueDivider { field, sums: ResidueSums::new(field.modulus()), minus_inverse };
    let plus = |minus| field.negate(&minus);
    quotient(ring, &divider, [a, b], &b.coefficients, plus, limits)
}
