//! The number-theoretic transform: products of long polynomials modulo a prime of a special form.
//!
//! A polynomial modulo x^2m - r^2 is known from its remainders modulo x^m - r and x^m + r. The transform
//! splits again and again until only values at single points are left. There, a product costs one
//! multiplication per point, and then all the steps are undone. (Bernstein, "Multidigit multiplication
//! for mathematicians", 2001, explains it in this way.)
//!
//! There is one algorithm and two kinds of [`Arithmetic`] under it: floating point for processors that
//! can multiply and add in one step, and whole numbers for all others.

// Each processor uses one of the two, and the tests use both.
#[allow(dead_code)]
mod float;
#[allow(dead_code)]
mod whole;

#[allow(unused_imports)]
pub(crate) use {float::Float, whole::Whole};

use crate::Modulus;
use sorrel_base::{Limits, Result};
use std::array::from_fn;

/// The arithmetic that is faster on the processor that this code is built for.
#[cfg(any(target_feature = "fma", target_arch = "aarch64", target_arch = "riscv64"))]
pub(crate) type Fastest = Float;
#[cfg(not(any(target_feature = "fma", target_arch = "aarch64", target_arch = "riscv64")))]
pub(crate) type Fastest = Whole;

/// Arithmetic modulo one prime, where results may be larger than the prime for a while.
///
/// Between two steps of the transform every value is "loose". The comments of each kind say how large
/// that is, and why nothing overflows.
pub(crate) trait Arithmetic: Copy + Send + Sync {
    type Value: Copy + Default + Send + Sync;
    /// A factor that is prepared for many products.
    type Root: Copy + Default + Send + Sync;
    /// Each prime adds at least this many bits to the size of the numbers that several of them can tell
    /// apart.
    const BITS: f64;
    /// Primes that are 1 modulo 2^32.
    const PRIMES: [u64; 8];

    fn new(p: Modulus) -> Self;
    fn root(&self, value: u64) -> Self::Root;
    /// The factor with the other sign. It must not be zero.
    fn negate_root(&self, root: Self::Root) -> Self::Root;
    /// A word modulo the prime.
    fn load(&self, word: u64) -> Self::Value;
    /// The residue that a loose value stands for.
    fn store(&self, value: Self::Value) -> u64;
    fn add(&self, a: Self::Value, b: Self::Value) -> Self::Value;
    /// `a - b` for a `b` that is reduced, settled or a product.
    fn sub(&self, a: Self::Value, b: Self::Value) -> Self::Value;
    /// `a - b` for a `b` that is a sum of two of those.
    fn sub_sum(&self, a: Self::Value, b: Self::Value) -> Self::Value;
    fn mul(&self, a: Self::Value, b: Self::Root) -> Self::Value;
    /// The product of two values.
    fn product(&self, a: Self::Value, b: Self::Value) -> Self::Value;
    /// The same residue, as small as it takes for four more additions.
    fn reduce(&self, a: Self::Value) -> Self::Value;
    /// The same residue after one addition, small enough to be loose.
    fn settle(&self, a: Self::Value) -> Self::Value;
}

/// Pieces of this many points fit into the first cache, even a small one.
const NEAR: usize = 2048;

/// The roots of unity for transforms modulo one prime.
pub(crate) struct Table<A: Arithmetic> {
    pub arithmetic: A,
    pub prime: Modulus,
    /// Block j of a level splits x^2m - r^2 into x^m - r and x^m + r for r = roots[j]. All levels share
    /// the list. The inverses are in it, too: see `inverse_root`.
    roots: Vec<A::Root>,
}

/// Below this many points, the additional steps for a part of a power of two take longer than the rest of
/// that power. The smallest part must have 16 points, so this has to be at least 128.
const SHORT: usize = 4096;

/// How many points a transform needs for this many coefficients: a power of two, or 5, 6 or 7 eighths of
/// one.
pub(crate) fn length(coefficients: usize) -> usize {
    let whole = coefficients.max(16).next_power_of_two();
    if whole < SHORT { whole } else { coefficients.next_multiple_of(whole / 8) }
}

/// Walks through the four quarters of a block at the same time.
#[inline(always)]
fn quarters<T>(x: &mut [T]) -> impl Iterator<Item = (((&mut T, &mut T), &mut T), &mut T)> {
    let quarter = x.len() / 4;
    let (a, rest) = x.split_at_mut(quarter);
    let (b, rest) = rest.split_at_mut(quarter);
    let (c, d) = rest.split_at_mut(quarter);
    a.iter_mut().zip(b).zip(c).zip(d)
}

impl<A: Arithmetic> Table<A> {
    /// Roots for up to this many points, modulo one of the primes.
    pub fn new(prime: u64, points: usize) -> Table<A> {
        let prime = Modulus::new(prime).expect("the primes are fixed");
        let arithmetic = A::new(prime);
        let order = prime.value() - 1;
        // A root of order 2^k has -1 as its power 2^(k-1), so any number that is no square will do.
        let base = (2..).find(|&g| prime.power(g, order / 2) == order).unwrap_or(1);
        let count = (points.next_power_of_two() / 2).max(2);
        let mut values = Vec::with_capacity(count);
        values.push(1);
        // The exponent of roots[j] is a sum over the bits of j, so each half of the list is the other
        // half times one root.
        while values.len() < count {
            let step = prime.fixed(prime.power(base, order / (4 * values.len() as u64)));
            values.extend_from_within(..);
            let half = values.len() / 2;
            values[half..].iter_mut().for_each(|x| *x = prime.mul_fixed(*x, step));
        }
        let roots = values.into_iter().map(|x| arithmetic.root(x)).collect();
        Table { arithmetic, prime, roots }
    }

    /// The constant r of block `j`, which stands for the polynomial x^m - r.
    fn constant(&self, j: usize) -> u64 {
        let (order, mut root) = (self.prime.value() - 1, 1);
        let base = (2..).find(|&g| self.prime.power(g, order / 2) == order).unwrap_or(1);
        for bit in 0..usize::BITS - j.leading_zeros() {
            if j >> bit & 1 == 1 {
                root = self.prime.mul(root, self.prime.power(base, order >> (bit + 1)));
            }
        }
        root
    }

    /// Transforms the coefficients in `x`, whose length comes from [`length`]. All that are not zero have
    /// to be among the first `used`.
    pub fn forward(&self, x: &mut [A::Value], used: usize, limits: &Limits) -> Result<()> {
        let whole = x.len().next_power_of_two();
        if x.len() == whole {
            return self.forward_block(x, 0, used, limits);
        }
        // For a length such as 7/8, make the remainders for blocks of 4/8, 2/8 and 1/8.
        let eighth = whole / 8;
        let source = x[..used].to_vec();
        let mut place = 0;
        for size in [4 * eighth, 2 * eighth, eighth] {
            if place + size <= x.len() {
                let j = place / size;
                self.fold(&mut x[place..place + size], &source, self.constant(j));
                self.forward_block(&mut x[place..place + size], j, size, limits)?;
                place += size;
            }
        }
        Ok(())
    }

    /// The remainder of a polynomial modulo x^m - r, where m is the length of `out`.
    fn fold(&self, out: &mut [A::Value], source: &[A::Value], r: u64) {
        let f = self.arithmetic;
        let factor = f.root(r);
        let mut parts = source.chunks(out.len()).rev();
        let last = parts.next().unwrap_or(&[]);
        out[..last.len()].copy_from_slice(last);
        out[last.len()..].fill(A::Value::default());
        for part in parts {
            for (out, &x) in out.iter_mut().zip(part) {
                *out = f.settle(f.add(f.mul(*out, factor), f.reduce(x)));
            }
        }
    }

    /// Undoes `forward`, times the length of the block that each point went through. `scales` tells how to
    /// make up for that.
    pub fn backward(&self, x: &mut [A::Value], limits: &Limits) -> Result<()> {
        let whole = x.len().next_power_of_two();
        if x.len() == whole {
            return self.backward_block(x, 0, limits);
        }
        let eighth = whole / 8;
        let mut place = 0;
        for size in [4 * eighth, 2 * eighth, eighth] {
            if place + size <= x.len() {
                self.backward_block(&mut x[place..place + size], place / size, limits)?;
                self.join(&mut x[..place + size], size);
                place += size;
            }
        }
        Ok(())
    }

    /// Puts the remainder modulo another block together with what is known already.
    ///
    /// The first part of `x` is a polynomial A that is right modulo the product M of the blocks before.
    /// The last `size` values are the remainder B modulo x^size - r. The result is A + M * D, where D is
    /// (B - A) / M modulo x^size - r.
    fn join(&self, x: &mut [A::Value], size: usize) {
        let (known, new) = x.split_at_mut(x.len() - size);
        if known.is_empty() {
            return;
        }
        let modulus = self.product_of_blocks(known.len(), size);
        self.quotient(new, known, &modulus);
        let f = self.arithmetic;
        for (part, &c) in known.chunks_mut(size).zip(&modulus).filter(|(_, c)| **c != 0) {
            let c = f.root(c);
            for (a, &d) in part.iter_mut().zip(new.iter()) {
                *a = f.settle(f.add(f.reduce(*a), f.mul(d, c)));
            }
        }
    }

    /// Turns the remainder B into D. The modulus M is a polynomial in x^size, which is r here.
    fn quotient(&self, new: &mut [A::Value], known: &[A::Value], modulus: &[u64]) {
        let (f, p) = (self.arithmetic, self.prime);
        let r = self.constant(known.len() / new.len());
        let value = modulus.iter().rev().fold(0, |sum, &c| p.mul_add(sum, r, c));
        let inverse = f.root(p.inverse(value).expect("different blocks have no common factor"));
        let mut remainder = vec![A::Value::default(); new.len()];
        self.fold(&mut remainder, known, r);
        for (new, &a) in new.iter_mut().zip(&remainder) {
            *new = f.mul(f.sub(f.reduce(*new), f.reduce(a)), inverse);
        }
    }

    /// The product of the blocks that cover the first `covered` points, as a polynomial in x^size. The
    /// highest coefficient is 1.
    fn product_of_blocks(&self, covered: usize, size: usize) -> Vec<u64> {
        let p = self.prime;
        let mut product = vec![1];
        let (mut place, mut block) = (0, 1 << covered.ilog2());
        while place < covered {
            let steps = block / size;
            let constant = p.negate(self.constant(place / block));
            let mut next = vec![0; product.len() + steps];
            for (i, &c) in product.iter().enumerate() {
                next[i + steps] = p.add(next[i + steps], c);
                next[i] = p.add(next[i], p.mul(c, constant));
            }
            product = next;
            place += block;
            block /= 2;
        }
        product
    }

    /// What each point has to be multiplied with so that `backward` gives the coefficients themselves:
    /// pairs of a number of points and their factor.
    pub fn scales(&self, points: usize) -> Vec<(usize, u64)> {
        let p = self.prime;
        let scale = |size: usize| (size, p.inverse(p.reduce(size as u64)).expect("a power of two"));
        let whole = points.next_power_of_two();
        if points == whole {
            return vec![scale(points)];
        }
        let mut left = points;
        let mut result = Vec::new();
        for size in [whole / 2, whole / 4, whole / 8] {
            if left >= size {
                result.push(scale(size));
                left -= size;
            }
        }
        result
    }

    fn forward_block(
        &self,
        x: &mut [A::Value],
        j: usize,
        used: usize,
        limits: &Limits,
    ) -> Result<()> {
        if x.len() > NEAR {
            limits.check()?;
            self.forward_step(x, j, used);
            let quarter = x.len() / 4;
            for (k, part) in x.chunks_exact_mut(quarter).enumerate() {
                self.forward_block(part, 4 * j + k, quarter, limits)?;
            }
            return Ok(());
        }
        let length = x.len();
        let (mut size, mut first) = (length, j);
        while size >= 16 {
            for (k, block) in x.chunks_exact_mut(size).enumerate() {
                self.forward_step(block, first + k, if size == length { used } else { size });
            }
            size /= 4;
            first *= 4;
        }
        if size == 8 {
            for (k, block) in x.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                self.forward_half(block, first + k);
            }
            first *= 2;
        }
        self.forward_last(x, first);
        Ok(())
    }

    #[inline(always)]
    fn forward_four(f: A, [a, b, c, d]: [A::Value; 4], [r, s, t]: [A::Root; 3]) -> [A::Value; 4] {
        let a = f.reduce(a);
        let (c, d) = (f.mul(c, r), f.mul(d, r));
        let (e, g) = (f.add(a, c), f.sub(a, c));
        let (h, i) = (f.mul(f.add(b, d), s), f.mul(f.sub(b, d), t));
        [f.add(e, h), f.sub(e, h), f.add(g, i), f.sub(g, i)]
    }

    /// Two levels at once: block `j` into four. In the first step of all, the upper half is often zero.
    fn forward_step(&self, x: &mut [A::Value], j: usize, used: usize) {
        let f = self.arithmetic;
        let roots = [self.roots[j], self.roots[2 * j], self.roots[2 * j + 1]];
        let is_half = 2 * used <= x.len();
        for (((a, b), c), d) in quarters(x) {
            [*a, *b, *c, *d] = if is_half {
                Self::forward_two(f, [*a, *b], roots)
            } else {
                Self::forward_four(f, [*a, *b, *c, *d], roots)
            };
        }
    }

    /// The same as `forward_four` for `c` and `d` that are zero.
    #[inline(always)]
    fn forward_two(f: A, [a, b]: [A::Value; 2], [_, s, t]: [A::Root; 3]) -> [A::Value; 4] {
        let a = f.reduce(a);
        let (h, i) = (f.mul(b, s), f.mul(b, t));
        [f.add(a, h), f.sub(a, h), f.add(a, i), f.sub(a, i)]
    }

    fn forward_half(&self, x: &mut [A::Value], j: usize) {
        let f = self.arithmetic;
        let (a, b) = x.split_at_mut(4);
        for (a, b) in a.iter_mut().zip(b) {
            let (left, right) = (f.reduce(*a), f.mul(*b, self.roots[j]));
            (*a, *b) = (f.add(left, right), f.sub(left, right));
        }
    }

    /// The last two levels, whose blocks are four neighbours. Sixteen values are done together and
    /// turned around on the way, so that a vector register holds four values of the same kind.
    fn forward_last(&self, x: &mut [A::Value], first: usize) {
        for (k, x) in x.as_chunks_mut::<16>().0.iter_mut().enumerate() {
            let j = first + 4 * k;
            let (near, far) = (&self.roots[j..j + 4], &self.roots[2 * j..2 * j + 8]);
            let lanes: [[A::Value; 4]; 4] = from_fn(|lane| {
                let roots = [near[lane], far[2 * lane], far[2 * lane + 1]];
                Self::forward_four(self.arithmetic, from_fn(|i| x[4 * lane + i]), roots)
            });
            *x = from_fn(|i| lanes[i % 4][i / 4]);
        }
    }

    fn backward_block(&self, x: &mut [A::Value], j: usize, limits: &Limits) -> Result<()> {
        if x.len() > NEAR {
            limits.check()?;
            let quarter = x.len() / 4;
            for (k, part) in x.chunks_exact_mut(quarter).enumerate() {
                self.backward_block(part, 4 * j + k, limits)?;
            }
            self.backward_step(x, j);
            return Ok(());
        }
        let levels = x.len().ilog2();
        self.backward_last(x, j << (levels - 2));
        let mut size = 4;
        if levels % 2 == 1 {
            size = 8;
            for (k, block) in x.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                self.backward_half(block, (j << (levels - 3)) + k);
            }
        }
        while size < x.len() {
            size *= 4;
            let first = j << (levels - size.ilog2());
            for (k, block) in x.chunks_exact_mut(size).enumerate() {
                self.backward_step(block, first + k);
            }
        }
        Ok(())
    }

    /// The inverse of `roots[j]`. The roots from 2^k to 2^(k+1) - 1 go around half of the unit circle, so
    /// the inverse of each is the one on the other side, with a minus sign.
    #[inline(always)]
    fn inverse_root(&self, j: usize) -> A::Root {
        if j == 0 {
            return self.roots[0];
        }
        self.arithmetic.negate_root(self.roots[3 * (1 << j.ilog2()) - 1 - j])
    }

    #[inline(always)]
    fn backward_four(f: A, [a, b, c, d]: [A::Value; 4], [r, s, t]: [A::Root; 3]) -> [A::Value; 4] {
        let (e, g) = (f.add(a, b), f.add(c, d));
        let (h, i) = (f.mul(f.sub(a, b), s), f.mul(f.sub(c, d), t));
        [
            f.reduce(f.add(e, g)),
            f.settle(f.add(h, i)),
            f.mul(f.sub_sum(e, g), r),
            f.mul(f.sub(h, i), r),
        ]
    }

    fn backward_step(&self, x: &mut [A::Value], j: usize) {
        let roots = [j, 2 * j, 2 * j + 1].map(|j| self.inverse_root(j));
        for (((a, b), c), d) in quarters(x) {
            [*a, *b, *c, *d] = Self::backward_four(self.arithmetic, [*a, *b, *c, *d], roots);
        }
    }

    fn backward_half(&self, x: &mut [A::Value], j: usize) {
        let f = self.arithmetic;
        let root = self.inverse_root(j);
        let (a, b) = x.split_at_mut(4);
        for (a, b) in a.iter_mut().zip(b) {
            (*a, *b) = (f.reduce(f.add(*a, *b)), f.mul(f.sub(*a, *b), root));
        }
    }

    fn backward_last(&self, x: &mut [A::Value], first: usize) {
        let f = self.arithmetic;
        for (k, x) in x.as_chunks_mut::<16>().0.iter_mut().enumerate() {
            let y = *x;
            let j = first + 4 * k;
            let near: [A::Root; 4] = from_fn(|lane| self.inverse_root(j + lane));
            let far: [A::Root; 8] = from_fn(|lane| self.inverse_root(2 * j + lane));
            for lane in 0..4 {
                let four = [y[lane], y[4 + lane], y[8 + lane], y[12 + lane]];
                let roots = [near[lane], far[2 * lane], far[2 * lane + 1]];
                x[4 * lane..4 * lane + 4].copy_from_slice(&Self::backward_four(f, four, roots));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::residues;
    use sorrel_base::Random;

    /// The product of two polynomials through the transform.
    fn product<A: Arithmetic>(table: &Table<A>, points: usize, a: &[u64], b: &[u64]) -> Vec<u64> {
        let f = table.arithmetic;
        let transformed = |a: &[u64]| {
            let mut x: Vec<A::Value> = a.iter().map(|&a| f.load(a)).collect();
            x.resize(points, A::Value::default());
            table.forward(&mut x, a.len(), &Limits::none()).unwrap();
            x
        };
        let (mut x, y) = (transformed(a), transformed(b));
        let scales = table.scales(points);
        assert_eq!(scales.iter().map(|(count, _)| count).sum::<usize>(), points);
        let each =
            scales.iter().flat_map(|&(count, scale)| std::iter::repeat_n(f.root(scale), count));
        for ((x, y), scale) in x.iter_mut().zip(y).zip(each) {
            *x = f.product(f.mul(*x, scale), y);
        }
        table.backward(&mut x, &Limits::none()).unwrap();
        x.into_iter().map(|x| f.store(x)).collect()
    }

    fn check<A: Arithmetic>(random: &mut Random, m: usize, n: usize, is_extreme: bool) {
        let points = length(m + n - 1);
        for prime in A::PRIMES {
            let (a, b) =
                (residues(random, m, prime, is_extreme), residues(random, n, prime, is_extreme));
            let table = Table::<A>::new(prime, points);
            let mut slow = vec![0; points];
            for (i, &x) in a.iter().enumerate() {
                table.prime.add_multiple(&mut slow[i..i + n], x, &b);
            }
            assert_eq!(product(&table, points, &a, &b), slow, "{m} by {n} modulo {prime}");
        }
    }

    fn check_all<A: Arithmetic>() {
        let mut random = Random::new(5);
        for (m, n) in [
            (1, 1),
            (16, 17),
            (20, 21),
            (30, 19),
            (28, 29),
            (32, 33),
            (90, 71),
            (100, 93),
            (300, 5),
            (260, 253),
            (700, 900),
        ] {
            check::<A>(&mut random, m, n, false);
            check::<A>(&mut random, m, n, true);
        }
    }

    #[test]
    fn products_in_floating_point() {
        check_all::<Float>();
    }

    #[test]
    fn products_in_whole_numbers() {
        check_all::<Whole>();
    }

    #[test]
    fn large_products() {
        let mut random = Random::new(6);
        for points in [5 * 4096, 7 * 4096, 32768] {
            check::<Float>(&mut random, points - 40, 41, true);
            check::<Whole>(&mut random, points - 40, 41, true);
        }
    }

    #[test]
    fn the_primes_are_what_they_should_be() {
        fn check<A: Arithmetic>() {
            let mut p = (((A::BITS + 0.01).exp2() as u64) >> 32 << 32) + 1 + (1 << 32);
            for prime in A::PRIMES {
                assert!((prime as f64).log2() > A::BITS);
                p -= 1 << 32;
                while !crate::is_prime(p) {
                    p -= 1 << 32;
                }
                assert_eq!(p, prime);
            }
        }
        check::<Float>();
        check::<Whole>();
    }

    #[test]
    fn lengths() {
        assert_eq!([1, 16, 17, 33, 1025, 2048].map(length), [16, 16, 32, 64, 2048, 2048]);
        assert_eq!([2049, 2560, 2561, 3073].map(length), [2560, 2560, 3072, 3584]);
        assert_eq!([3585, 4096, 4097, 7169].map(length), [4096, 4096, 5120, 8192]);
    }

    #[test]
    fn a_transform_can_be_stopped() {
        let table = Table::<Fastest>::new(Fastest::PRIMES[0], 1 << 13);
        let limits = Limits::none().with_seconds(0.0).unwrap();
        assert!(table.forward(&mut vec![Default::default(); 1 << 13], 1, &limits).is_err());
        assert!(table.backward(&mut vec![Default::default(); 1 << 13], &limits).is_err());
    }
}
