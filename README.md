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

## Work on it

You need [uv](https://docs.astral.sh/uv/), [Rust](https://rustup.rs),
[cargo-deny](https://embarkstudios.github.io/cargo-deny/) and [pre-commit](https://pre-commit.com).
Then:

```sh
pre-commit install
./check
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
