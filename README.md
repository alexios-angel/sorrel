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

## Licence

[LGPL-3.0-or-later](COPYING.LESSER), like FLINT. [NOTICE](NOTICE) names the files with code from
other projects.
