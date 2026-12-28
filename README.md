# Sorrel

A computer algebra system in pure Rust, with Python bindings. It is meant to take over what FLINT,
PARI/GP and SageMath are used for. Sorrel is a herb like sage, and the word for a rust-red horse,
because it is built to run.

```pycon
>>> from sorrel import GF, QQ, Matrix
>>> x = QQ["x"].gen()
>>> (x**2 - 1).gcd(x**3 - 1)
x - 1
>>> print(GF(7)(3) ** -1)
5
>>> print(Matrix(QQ, [[2, 1], [1, 3]]).inv())
Matrix([[3/5, -1/5], [-1/5, 2/5]])
>>> x ^ 2
Traceback (most recent call last):
TypeError: ^ is not a power in Python. Write a ** b instead
>>> x + 0.5
Traceback (most recent call last):
TypeError: 0.5 is a rounded number, and Sorrel is exact. Write QQ(1, 2) instead

```

## What there is

Everything below is written in Rust. The level compares an area with FLINT 3.6.0 on the same machine, and
calls from Python with python-flint. The slowest benchmark of an area takes at most 1.1 times as long at
the level *level*, at most twice as long at *close*, and longer at *correct*. The last columns say how many times as long the slowest benchmark takes, and how
many of them take at most twice as long. The first number is for the setting `best` and the second for
`small`, see [Benchmarks](#benchmarks).

| Area | What works | What doesn't | Level | Slowest | At most twice |
|---|---|---|---|---|---|
| Integers | arithmetic, gcd, roots, powers modulo n, text; primes below 2^64 | factoring, larger primes | correct | 10.7, 5.7 | 17, 15 of 27 |
| Fractions | arithmetic, rounding, conversion to and from `Fraction` | | correct | 3.2, 2.7 | 2, 2 of 3 |
| Integers mod n, GF(p) | arithmetic, inverses, powers | square roots, logarithms | correct | 2.1, 1.9 | 4, 5 of 5 |
| GF(p^k) | arithmetic, standard and own moduli, lifting | maps between two such fields | correct | 1.6, 2.3 | 6, 5 of 6 |
| Polynomials in one variable mod p | arithmetic, gcd, resultant, values, interpolation, powers modulo f, irreducibility | factoring | correct | 2.9, 2.0 | 6, 11 of 11 |
| The same over ZZ, QQ | arithmetic, gcd, resultant, values, interpolation, composition | factoring, several variables | correct | 7.3, 2.6 | 2, 4 of 6 |
| Matrices mod p | product, determinant, inverse, solving, rank, echelon form, kernel, characteristic polynomial | eigenvalues | close | 1.4, 1.8 | 8, 8 of 8 |
| The same over ZZ, QQ | the same | Hermite and Smith forms, lattice reduction | correct | 2.3, 2.0 | 5, 5 of 6 |
| Calls from Python | `int`, `Fraction` and NumPy arrays go in and out; limits on time and memory; Ctrl-C | | correct | 2.9, 2.9 | 10, 10 of 12 |

## Work on it

You need [uv](https://docs.astral.sh/uv/), [Rust](https://rustup.rs),
[cargo-deny](https://embarkstudios.github.io/cargo-deny/) and [pre-commit](https://pre-commit.com).
Then:

```sh
pre-commit install
./check
```

## Add something

Every new function gets an example that runs as a test, a test that checks its answers in a second way,
an operation in `comparison/operations.py`, and a planned mistake in `tests/breaks.toml` that its tests
have to notice. `tests/break.py` makes these mistakes one by one.

### A ring

A ring is a small value, and its elements are plain data that don't know their ring. This one has the
numbers a + b·i with integers a and b:

```rust
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_matrix::{Entries, Matrices, Matrix};
use sorrel_ring::{Ring, ZZ, laws};

#[derive(Clone, Debug, PartialEq)]
struct Gaussian;

impl Ring for Gaussian {
    type Element = [Integer; 2];

    fn zero(&self) -> Self::Element {
        self.integer(&Integer::ZERO)
    }
    fn one(&self) -> Self::Element {
        self.integer(&Integer::ONE)
    }
    fn integer(&self, n: &Integer) -> Self::Element {
        [n.clone(), Integer::ZERO]
    }
    fn is_zero(&self, a: &Self::Element) -> bool {
        a[0].is_zero() && a[1].is_zero()
    }
    fn add(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        [&a[0] + &b[0], &a[1] + &b[1]]
    }
    fn sub(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        [&a[0] - &b[0], &a[1] - &b[1]]
    }
    fn negate(&self, a: &Self::Element) -> Self::Element {
        self.sub(&self.zero(), a)
    }
    fn mul(&self, a: &Self::Element, b: &Self::Element) -> Self::Element {
        [&a[0] * &b[0] - &a[1] * &b[1], &a[0] * &b[1] + &a[1] * &b[0]]
    }
    fn divide(&self, a: &Self::Element, b: &Self::Element) -> Result<Self::Element> {
        // Times c - d*i, the divisor c + d*i becomes the integer c^2 + d^2.
        let size = &b[0] * &b[0] + &b[1] * &b[1];
        let [x, y] = self.mul(a, &[b[0].clone(), -&b[1]]);
        Ok([ZZ.divide(&x, &size)?, ZZ.divide(&y, &size)?])
    }
    fn characteristic(&self) -> Integer {
        Integer::ZERO
    }
    fn size(&self) -> Integer {
        Integer::ZERO
    }
    fn text(&self, a: &Self::Element) -> String {
        format!("{} + {}*i", a[0], a[1])
    }
}

// The usual ways to compute with matrices are right for every ring.
impl Entries for Gaussian {}

let number = |a: i64, b: i64| [Integer::from(a), Integer::from(b)];
let some = [number(0, 0), number(1, 0), number(0, 1), number(-2, 3), number(5, 5)];
assert_eq!(laws::check(&Gaussian, &some), Ok(()));

let a = Matrix::new(2, 2, vec![number(1, 1), number(0, 2), number(3, 0), number(1, -1)]).unwrap();
let determinant = Matrices::new(Gaussian).determinant(&a, &Limits::none()).unwrap();
assert_eq!(determinant, number(2, -6));
```

`laws::check` tries the laws that every ring obeys, and all functions for whole lists. When a benchmark
shows that one of these functions is too slow, the ring replaces it, and everything above gets faster.

Python can use the rings in one list, at the end of `crates/sorrel-py/src/rings.rs`. A new one also needs
its lines in the table of conversions, `crates/sorrel-py/src/convert.rs`.

### An algorithm

Ask for the weakest trait that is enough, so that it works for as many rings as possible:

```rust
use sorrel_base::{Limits, Result};
use sorrel_int::Integer;
use sorrel_ring::{EuclideanDomain, ZZ};

/// The greatest common divisor of a whole list: of integers, or of polynomials over a field.
fn common_divisor<R: EuclideanDomain>(
    ring: &R,
    list: &[R::Element],
    limits: &Limits,
) -> Result<R::Element> {
    let mut common = ring.zero();
    for x in list {
        limits.check()?;
        [common, _, _] = ring.extended_gcd(&common, x, limits)?;
    }
    Ok(common)
}

let list = [12, 18, 30].map(Integer::from);
assert_eq!(common_divisor(&ZZ, &list, &Limits::none()), Ok(Integer::from(6)));
```

- Name the book or the paper that it comes from.
- Take `&Limits`, and ask `check` in every long loop. Then a user can stop it, or give it a limit.
- An input that makes no sense is an `Error`. Nothing may panic.
- Write a special version for one ring only when a benchmark shows that it pays.

### A kernel

A kernel is an innermost loop that takes nearly all the time. It is written once, in MLIR, and says what
one number of the result is:

```mlir
// kernels/matrix.mlir
%product = arith.muli %x_wide, %y_wide : i64
```

`uv run tools/kernels.py` turns it into Rust that computes many of these numbers side by side:

```rust,ignore
// crates/sorrel-word/src/generated/matrix.rs
let product: [[u64; COLUMNS]; ROWS] =
    from_fn(|i| from_fn(|j| x_wide[i].wrapping_mul(y_wide[j])));
```

Put the new kernel into `kernels/`, run the tool, and commit both files. `./check` fails when they don't
belong together. An operation that the tool doesn't know is refused by its name, and gets a line in
its table `OPERATIONS`. A kernel stays only if it is at least as fast as the same loop by hand.

### A Python function

It goes into the class that it belongs to. `each!` picks the Rust function for the ring once per call:

```rust,ignore
// crates/sorrel-py/src/matrix.rs
/// The sum of the entries on the diagonal.
///
/// >>> from sorrel import Matrix
/// >>> Matrix([[1, 2], [3, 4]]).trace()
/// 5
fn trace<'py>(&self, py: Python<'py>) -> Answer<'py> {
    wrap(
        py,
        each!(AnyMatrix, &*self.now(), a => {
            a.entry(a.space().trace(&a.matrix).map_err(Failure)?)
        }),
    )
}
```

Its types go into the stub, and `./check` compares the two:

```python
# python/sorrel/_native.pyi
def trace(self) -> Any: ...
```

A function that may take long also gets `**limits` and does its work in `run`, as `det` does. Then Python
can do other things meanwhile, and Ctrl-C stops it. `uv run pytest` builds the package again by itself.

### From a prototype to Rust

A new idea may start in Python, in `python/sorrel/prototype/`, with nothing but the standard library and
Sorrel. Nothing else may import from there, and its tests call the function that users will call. Once
its name and its arguments no longer change:

1. Write it in Rust with the same name and arguments. The same tests now run on the new version.
2. Move the Python version to `tests/`, where it stays as a slow second opinion.
3. Compare both on random questions, and measure both.

```python
import random

from sorrel import ZZ


def gcd(a, b):
    """The former prototype."""
    while b:
        a, b = b, a % b
    return abs(a)


def test_gcd_like_the_prototype():
    for _ in range(100):
        a, b = (ZZ(random.getrandbits(200)) for _ in range(2))
        assert a.gcd(b) == gcd(a, b)
```

## Compare it with others

`./compare` asks Sorrel, FLINT 3.6.0 and PARI 2.17.2 the same random questions from every area, and
prints each difference after making it as small as it can. Half of the questions go to the build for
this processor, and half to the one for any x86-64 processor.

```sh
./compare --count 100000
./compare Integers Matrices --seed monday
./compare --planted
```

The last one makes two mistakes on purpose, and fails unless both are found.

Where Sorrel has what [SymPy](https://sympy.org) has, it uses the same names. `./sympy` runs the examples
from SymPy's documentation with nothing changed but the imports. Each one passes, or fails, or needs
something that Sorrel refuses by its name.

```sh
./sympy
./sympy "Number theory" --only factorint,isprime --long
```

## Benchmarks

`./bench` asks Sorrel and a judge the same questions, and compares times, memory and answers. The judges
are FLINT 3.6.0, python-flint for calls from Python, and SymEngine for expressions. They run in a
[podman](https://podman.io) image, which the first run makes in about half an hour. Every question is
asked in two settings: `best` uses all that this processor can do, and `small` imitates a cheap machine,
with code for any x86-64 processor, one thread and 512 MB of memory.

```sh
./bench --list
./bench multiply gcd --setting small
```

The questions are in `benchmarks/questions.py`. They were fixed before any tuning, and none is ever
changed or removed.

## Licence

[LGPL-3.0-or-later](COPYING.LESSER), like FLINT. [NOTICE](NOTICE) names the files with code from
other projects.
