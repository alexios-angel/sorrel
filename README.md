# Sorrel

A computer algebra system in pure Rust, with Python bindings. It is meant to take over what FLINT,
PARI/GP and SageMath are used for. Sorrel is a herb like sage, and the word for a rust-red horse,
because it is built to run.

Nothing of that works yet: so far there are only the checks that everything else will have to pass.

## Work on it

You need [uv](https://docs.astral.sh/uv/), [Rust](https://rustup.rs),
[cargo-deny](https://embarkstudios.github.io/cargo-deny/) and [pre-commit](https://pre-commit.com).
Then:

```sh
pre-commit install
./check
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
