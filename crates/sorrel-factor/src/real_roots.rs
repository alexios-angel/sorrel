//! The real roots of polynomials with integer coefficients, each one in an interval of its own.
//!
//! By Descartes' rule, a polynomial has at most as many roots above 0 as its coefficients have changes of
//! sign, and exactly one if there is one change. So a search cuts the numbers above 0 into pieces, maps
//! each piece back to all numbers above 0, and goes on until there is one change of sign or none. The pieces
//! follow the continued fractions of the roots (Akritas, Strzeboński and Vigklas, "Improving the performance
//! of the continued fractions method using new bounds of positive roots", Nonlinear Analysis: Modelling and
//! Control 13, 2008).
//!
//! The steps, and so the intervals, are those of SymPy's `polys/rootisolation.py` (Copyright 2006-2023 SymPy
//! Development Team, BSD licence).

use crate::square_free;
use sorrel_base::{Error, Limits, Result};
use sorrel_int::{Fraction, Integer};
use sorrel_poly::{Poly, PolyRing};
use sorrel_ring::Integers;

/// The two ends, the lower one first. The root lies strictly between them, or it is known exactly and both
/// ends are equal to it.
pub type Interval = [Fraction; 2];

/// Where to look for real roots, and in how short intervals they are wanted.
#[derive(Clone, Default, Debug)]
pub struct RootSearch {
    /// Roots below this number are left out.
    pub from: Option<Fraction>,
    /// Roots above this number are left out.
    pub to: Option<Fraction>,
    /// Each interval has to be shorter than this.
    pub eps: Option<Fraction>,
}

/// All real roots, sorted, each with an interval that no other root is in, and with its multiplicity. Two
/// intervals can have an end in common. The polynomial 0 is refused, since everything is a root of it.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_factor::{RootSearch, real_roots};
/// use sorrel_poly::PolyRing;
/// use sorrel_ring::ZZ;
/// let ring = PolyRing::new(ZZ, "x");
/// // (x^2 - 3) (x + 1)^2
/// let f = ring.from_integers([-3, -6, -2, 2, 1]);
/// let roots = real_roots(&ring, &f, &RootSearch::default(), &Limits::none()).unwrap();
/// let texts: Vec<_> = roots.iter().map(|([u, v], n)| format!("{u}..{v} {n}")).collect();
/// assert_eq!(texts, ["-2..-1 1", "-1..-1 2", "1..2 1"]);
/// ```
pub fn real_roots(
    ring: &PolyRing<Integers>,
    f: &[Integer],
    search: &RootSearch,
    limits: &Limits,
) -> Result<Vec<(Interval, usize)>> {
    check_eps(search.eps.as_ref())?;
    let work = Work { ring, limits, is_scaling: false };
    let parts = square_free(ring, refuse_zero(f)?, limits)?.factors;
    let at_zero = parts.iter().filter(|(f, _)| f[0].is_zero() && search.has(&Fraction::ZERO));
    let mut roots: Vec<_> = at_zero.map(|(_, n)| ([Fraction::ZERO, Fraction::ZERO], *n)).collect();
    for is_mirrored in [false, true] {
        roots.extend(work.roots_on_one_side(&parts, search, is_mirrored)?);
    }
    roots.sort_unstable();
    Ok(roots)
}

/// Makes the interval around a root shorter, step by step, until it is shorter than `eps`, but takes at most
/// so many steps. There has to be exactly one root inside, and 0 must not be. An end may be a root, too, which
/// doesn't count.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_factor::refine_root;
/// use sorrel_int::Fraction;
/// use sorrel_poly::PolyRing;
/// use sorrel_ring::ZZ;
/// let ring = PolyRing::new(ZZ, "x");
/// let f = ring.from_integers([-3, 0, 1]);
/// let start = [Fraction::from(1), Fraction::from(2)];
/// let eps = Fraction::new(1, 100).unwrap();
/// let [u, v] = refine_root(&ring, &f, &start, Some(&eps), None, &Limits::none()).unwrap();
/// assert_eq!([u.to_string(), v.to_string()], ["19/11", "26/15"]);
/// ```
pub fn refine_root(
    ring: &PolyRing<Integers>,
    f: &[Integer],
    interval: &Interval,
    eps: Option<&Fraction>,
    steps: Option<usize>,
    limits: &Limits,
) -> Result<Interval> {
    check_eps(eps)?;
    let [s, t] = if interval[0] <= interval[1] { [0, 1] } else { [1, 0] }.map(|i| &interval[i]);
    if s.is_negative() && *t > Fraction::ZERO {
        return Err(Error::invalid(format!("Cannot refine a real root in ({s}, {t})")));
    }
    let work = Work { ring, limits, is_scaling: false };
    if s.is_negative() {
        let [s, t] = work.refine(&mirrored(f), [&-t.clone(), &-s.clone()], eps, steps)?;
        return Ok([-t, -s]);
    }
    work.refine(f, [s, t], eps, steps)
}

/// How many different real roots there are between two numbers, or at one of them. Without a number, that
/// side is open to infinity. The polynomial 0 is refused.
///
/// ```
/// use sorrel_base::Limits;
/// use sorrel_factor::count_real_roots;
/// use sorrel_poly::PolyRing;
/// use sorrel_ring::ZZ;
/// let ring = PolyRing::new(ZZ, "x");
/// // (x - 1)^2 (x^2 - 2)
/// let f = ring.from_integers([-2, 4, -1, -2, 1]);
/// let count = |from, to| count_real_roots(&ring, &f, from, to, &Limits::none()).unwrap();
/// assert_eq!([count(None, None), count(Some(&1.into()), None)], [3, 2]);
/// ```
pub fn count_real_roots(
    ring: &PolyRing<Integers>,
    f: &[Integer],
    from: Option<&Fraction>,
    to: Option<&Fraction>,
    limits: &Limits,
) -> Result<usize> {
    if let (Some(from), Some(to)) = (from, to)
        && from > to
    {
        return Err(Error::invalid(format!("{from} is above {to}")));
    }
    let work = Work { ring, limits, is_scaling: true };
    let parts = square_free(ring, refuse_zero(f)?, limits)?.factors;
    let counts = parts.iter().map(|(part, _)| work.count(part, from, to));
    counts.sum()
}

fn refuse_zero(f: &[Integer]) -> Result<&[Integer]> {
    if f.is_empty() { Err(Error::invalid("every number is a root of 0")) } else { Ok(f) }
}

fn check_eps(eps: Option<&Fraction>) -> Result<()> {
    match eps {
        Some(eps) if eps.is_negative() || eps.is_zero() => {
            Err(Error::invalid("'eps' must be a positive rational"))
        }
        _ => Ok(()),
    }
}

/// `f(-x)`.
fn mirrored(f: &[Integer]) -> Poly<Integers> {
    f.iter().enumerate().map(|(i, c)| if i % 2 == 1 { -c } else { c.clone() }).collect()
}

/// The polynomial without its root 0, if it has that root once.
fn without_zero(f: &[Integer]) -> &[Integer] {
    if f.first().is_some_and(Integer::is_zero) { &f[1..] } else { f }
}

/// How often the coefficients change their sign, where zeros don't count.
fn changes(f: &[Integer]) -> usize {
    let mut signs = f.iter().filter(|c| !c.is_zero()).map(Integer::is_negative);
    let mut last = signs.next();
    signs.filter(|&sign| last.replace(sign) != Some(sign)).count()
}

/// The k of a power 2^k that no root above 0 is below, if one is known.
///
/// It comes from the "local max quadratic" bound for 1 / x: each coefficient with the wrong sign is made up
/// for by one with the right sign, and those are used in halves, quarters and so on.
fn lower_bound(f: &[Integer]) -> Option<usize> {
    let size = |c: &Integer| c.bits() as i64 - 1;
    let is_right = |c: &Integer| c.is_negative() == f[0].is_negative();
    let mut uses = vec![1; f.len()];
    let mut bound: Option<i64> = None;
    for i in (1..f.len()).rev().filter(|&i| !f[i].is_zero() && !is_right(&f[i])) {
        let right = (0..i).rev().filter(|&j| !f[j].is_zero() && is_right(&f[j]));
        let bounds = right.map(|j| {
            let bits = uses[j] + size(&f[i]) - size(&f[j]);
            (bits.div_euclid((i - j) as i64), j)
        });
        // Of equal ones the first is taken, whose power is nearest.
        if let Some((bits, j)) = bounds.min_by_key(|(bits, _)| *bits) {
            uses[j] += 1;
            bound = bound.max(Some(bits));
        }
    }
    bound.and_then(|bits| usize::try_from(-1 - bits).ok())
}

impl RootSearch {
    fn has(&self, x: &Fraction) -> bool {
        self.from.as_ref().is_none_or(|from| from <= x) && self.to.as_ref().is_none_or(|to| x <= to)
    }
}

/// The numbers (a x + b) / (c x + d) for all x above 0. The roots of `f` above 0 are those x that belong to
/// roots of the polynomial at the start.
#[derive(Clone)]
struct Piece {
    f: Poly<Integers>,
    a: Integer,
    b: Integer,
    c: Integer,
    d: Integer,
}

impl Piece {
    /// All numbers above 0.
    fn whole(f: Poly<Integers>) -> Piece {
        Piece { f, a: Integer::ONE, b: Integer::ZERO, c: Integer::ZERO, d: Integer::ONE }
    }

    /// Whether this is one number, and not an interval.
    fn is_point(&self) -> bool {
        self.a == self.b && self.c == self.d
    }

    /// Takes the root at x = 0 out of the polynomial, if there is one.
    fn take_root(&mut self) -> Option<Piece> {
        if !self.f[0].is_zero() {
            return None;
        }
        self.f.remove(0);
        let (b, d) = (self.b.clone(), self.d.clone());
        Some(Piece { f: Vec::new(), a: b.clone(), b, c: d.clone(), d })
    }

    /// Both ends, the lower one first. A piece without an upper end has none.
    fn ends(&self) -> Result<Interval> {
        let s = Fraction::new(self.a.clone(), self.c.clone())?;
        let t = Fraction::new(self.b.clone(), self.d.clone())?;
        Ok(if s <= t { [s, t] } else { [t, s] })
    }

    /// The ends, or those of the other side of 0.
    fn interval(&self, is_mirrored: bool) -> Result<Interval> {
        let [s, t] = self.ends()?;
        Ok(if is_mirrored { [-t, -s] } else { [s, t] })
    }

    /// Whether the interval is as long as `eps` or longer.
    fn is_wider(&self, eps: &Fraction) -> bool {
        self.ends().is_ok_and(|[s, t]| &t - &s >= *eps)
    }

    /// Whether no number is inside both intervals.
    fn is_apart(&self, other: &Piece) -> Result<bool> {
        let ([s, t], [u, v]) = (self.ends()?, other.ends()?);
        Ok(t <= u || v <= s || (self.is_point() && other.is_point()))
    }
}

struct Work<'a> {
    ring: &'a PolyRing<Integers>,
    limits: &'a Limits,
    /// Whether a piece whose roots are all far away gets another scale. Otherwise, a search takes a number of
    /// steps for each binary digit of the distances. The intervals are other ones then.
    is_scaling: bool,
}

impl Work<'_> {
    /// Leaves out all x below a number.
    fn skip(&self, mut piece: Piece, below: &Integer) -> Result<Piece> {
        piece.f = self.ring.shift(&piece.f, below, self.limits)?;
        piece.b.add_product(&piece.a, below);
        piece.d.add_product(&piece.c, below);
        Ok(piece)
    }

    /// Leaves out the x that are known to be below all roots.
    fn skip_to_roots(&self, mut piece: Piece) -> Result<Piece> {
        let Some(bits) = lower_bound(&piece.f) else { return Ok(piece) };
        if !self.is_scaling || bits <= 4 {
            return self.skip(piece, &(&Integer::ONE << bits));
        }
        // The new x is the old one divided by 2^bits, so that the bound becomes 1.
        for (i, coefficient) in piece.f.iter_mut().enumerate() {
            *coefficient = &*coefficient << (bits * i);
        }
        piece.a = &piece.a << bits;
        piece.c = &piece.c << bits;
        self.skip(piece, &Integer::ONE)
    }

    /// The part with x below 1, as 1 / (x + 1).
    fn low_part(&self, mut piece: Piece) -> Result<Piece> {
        piece.f.reverse();
        let f = self.ring.shift(&self.ring.trim(piece.f), &Integer::ONE, self.limits)?;
        let (a, c) = (&piece.a + &piece.b, &piece.c + &piece.d);
        Ok(Piece { f, a: piece.b, b: a, c: piece.d, d: c })
    }

    /// A shorter piece around the same root, or the root itself.
    fn step(&self, piece: Piece) -> Result<Piece> {
        self.limits.check()?;
        if piece.is_point() {
            return Ok(piece);
        }
        let mut piece = self.skip_to_roots(piece)?;
        if let Some(root) = piece.take_root() {
            return Ok(root);
        }
        let mut high = self.skip(piece.clone(), &Integer::ONE)?;
        if let Some(root) = high.take_root() {
            return Ok(root);
        }
        if changes(&high.f) == 1 { Ok(high) } else { self.low_part(piece) }
    }

    /// Pieces that have exactly one root each, for all roots above 0 of a polynomial without multiple roots.
    fn isolate(&self, f: Poly<Integers>) -> Result<Vec<Piece>> {
        let (mut found, mut waiting) = (Vec::new(), vec![Piece::whole(f)]);
        while let Some(piece) = waiting.pop() {
            self.limits.check()?;
            match changes(&piece.f) {
                0 => {}
                1 => found.push(piece),
                _ => waiting.extend(self.split(piece, &mut found)?),
            }
        }
        Ok(found)
    }

    /// Leaves out what is below all roots, and cuts the rest in two at x = 1. Roots at the ends are found.
    fn split(&self, piece: Piece, found: &mut Vec<Piece>) -> Result<Vec<Piece>> {
        let mut piece = self.skip_to_roots(piece)?;
        found.extend(piece.take_root());
        let count = changes(&piece.f);
        if count < 2 {
            return Ok(vec![piece]);
        }
        let mut high = self.skip(piece.clone(), &Integer::ONE)?;
        let root = high.take_root();
        // By Budan's theorem, there are at most as many roots up to 1 as changes went away.
        let is_low_empty = count <= changes(&high.f) + usize::from(root.is_some());
        found.extend(root);
        if is_low_empty {
            return Ok(vec![high]);
        }
        let mut low = self.low_part(piece)?;
        low.take_root();
        Ok(vec![low, high])
    }

    /// The roots above 0, or those below 0, of coprime polynomials without multiple roots.
    fn roots_on_one_side(
        &self,
        parts: &[(Poly<Integers>, usize)],
        search: &RootSearch,
        is_mirrored: bool,
    ) -> Result<Vec<(Interval, usize)>> {
        let mut found: Vec<(Piece, usize)> = Vec::new();
        for (part, exponent) in parts {
            let part = without_zero(part);
            let part = if is_mirrored { mirrored(part) } else { part.to_vec() };
            let others = found.len();
            for piece in self.isolate(part)? {
                let piece = self.inside(self.short(piece, search)?, search, is_mirrored)?;
                let Some(piece) = piece else { continue };
                let piece = self.keep_apart(piece, &mut found[..others])?;
                found.push((piece, *exponent));
            }
        }
        found.iter().map(|(piece, n)| Ok((piece.interval(is_mirrored)?, *n))).collect()
    }

    /// Makes a piece shorter until it has two ends, and is as short as it was asked for.
    fn short(&self, mut piece: Piece, search: &RootSearch) -> Result<Piece> {
        while piece.c.is_zero() || search.eps.as_ref().is_some_and(|eps| piece.is_wider(eps)) {
            piece = self.step(piece)?;
        }
        Ok(piece)
    }

    /// Makes a piece and others with other roots shorter until they have nothing in common.
    fn keep_apart(&self, mut piece: Piece, others: &mut [(Piece, usize)]) -> Result<Piece> {
        for (other, _) in others {
            while !piece.is_apart(other)? {
                piece = self.step(piece)?;
                *other = self.step(other.clone())?;
            }
        }
        Ok(piece)
    }

    /// Makes a piece shorter until all of it lies where roots are looked for, or nothing of it.
    fn inside(
        &self,
        mut piece: Piece,
        search: &RootSearch,
        is_mirrored: bool,
    ) -> Result<Option<Piece>> {
        loop {
            let ends = piece.interval(is_mirrored)?;
            if ends.iter().all(|end| search.has(end)) {
                return Ok(Some(piece));
            }
            let is_below = search.from.as_ref().is_some_and(|from| ends[1] < *from);
            if is_below || search.to.as_ref().is_some_and(|to| ends[0] > *to) {
                return Ok(None);
            }
            piece = self.step(piece)?;
        }
    }

    /// All numbers between two others. For x = 0 it is at `t`, and for a large x near `s`.
    fn between(&self, f: &[Integer], s: &Fraction, t: &Fraction) -> Result<Piece> {
        let [(a, c), (b, d)] = [s, t].map(|x| (x.numerator().clone(), x.denominator().clone()));
        let f = self.moved(f, [&b, &a], [&d, &c])?;
        Ok(Piece { f, a, b, c, d })
    }

    /// The polynomial at (b + a x) / (d + c x), times the denominator to the power of its degree.
    fn moved(
        &self,
        f: &[Integer],
        above: [&Integer; 2],
        below: [&Integer; 2],
    ) -> Result<Poly<Integers>> {
        let [above, below] =
            [above, below].map(|line| self.ring.trim(line.map(Clone::clone).to_vec()));
        self.ring.transform(f, &above, &below, self.limits)
    }

    /// See [`refine_root`]. Neither end is below 0.
    fn refine(
        &self,
        f: &[Integer],
        [s, t]: [&Fraction; 2],
        eps: Option<&Fraction>,
        steps: Option<usize>,
    ) -> Result<Interval> {
        let mut piece = self.between(f, s, t)?;
        // If `t` is a root, that is x = 0 here. The next step would take it for the one inside.
        let zeros = piece.f.iter().take_while(|c| c.is_zero()).count();
        piece.f.drain(..zeros);
        if changes(&piece.f) != 1 && !piece.is_point() {
            let text = format!("there should be exactly one root in ({s}, {t}) interval");
            return Err(Error::invalid(text));
        }
        let mut left = steps.unwrap_or(if eps.is_some() { usize::MAX } else { 0 });
        while left > 0 && !piece.is_point() && eps.is_none_or(|eps| piece.is_wider(eps)) {
            piece = self.step(piece)?;
            left -= 1;
        }
        piece.ends()
    }

    /// The number of roots of a polynomial without multiple roots between two numbers, or at one of them.
    fn count(
        &self,
        f: &[Integer],
        from: Option<&Fraction>,
        to: Option<&Fraction>,
    ) -> Result<usize> {
        let zero = &Integer::ZERO;
        let inside = match (from, to) {
            (None, None) => {
                let below = self.moved(f, [zero, &Integer::from(-1)], [&Integer::ONE, zero])?;
                return Ok(self.count_above(&below)?
                    + self.count_above(f)?
                    + usize::from(f[0].is_zero()));
            }
            // s + x, and t - x
            (Some(s), None) => {
                self.moved(f, [s.numerator(), s.denominator()], [s.denominator(), zero])?
            }
            (None, Some(t)) => {
                self.moved(f, [t.numerator(), &-t.denominator()], [t.denominator(), zero])?
            }
            (Some(s), Some(t)) => self.between(f, s, t)?.f,
        };
        let mut count = self.count_above(&inside)?;
        for end in from.into_iter().chain(to.filter(|&to| from != Some(to))) {
            let value = self.moved(f, [end.numerator(), zero], [end.denominator(), zero])?;
            count += usize::from(value.is_empty());
        }
        Ok(count)
    }

    /// The number of roots above 0.
    fn count_above(&self, f: &[Integer]) -> Result<usize> {
        Ok(if f.is_empty() { 0 } else { self.isolate(without_zero(f).to_vec())?.len() })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sorrel_ring::{Ring, ZZ};

    /// The roots are 10^20 + 1, 10^20 + 2, 3 * 10^20 and 7.
    #[test]
    fn pieces_with_another_scale_have_one_root_each() {
        let (ring, limits) = (PolyRing::new(ZZ, "x"), Limits::none());
        let far = Integer::from(10).power(20);
        let roots = [&far + 1, &far + 2, &far * 3, Integer::from(7)];
        let factors = roots.iter().map(|root| vec![-root, Integer::ONE]);
        let work = Work { ring: &ring, limits: &limits, is_scaling: true };
        let pieces = work.isolate(factors.reduce(|f, g| ring.mul(&f, &g)).unwrap()).unwrap();
        assert_eq!(pieces.len(), roots.len());
        for piece in pieces {
            let ends = work.short(piece, &RootSearch::default()).unwrap().ends().unwrap();
            assert_eq!(count_inside(&roots, &ends), 1, "{ends:?}");
        }
    }

    fn count_inside(roots: &[Integer], [u, v]: &Interval) -> usize {
        let is_inside = |x: Fraction| if u == v { x == *u } else { *u < x && x < *v };
        roots.iter().filter(|root| is_inside(Fraction::from((*root).clone()))).count()
    }
}
