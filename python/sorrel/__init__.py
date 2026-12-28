"""Exact mathematics, fast: numbers, polynomials, matrices and formulas."""

import importlib.util
import numbers

from sorrel._native import (
    GF,
    QQ,
    ZZ,
    Element,
    Integer,
    LimitReached,
    Matrix,
    Polynomial,
    Rational,
    Ring,
    Unproven,
    Unsupported,
    Zmod,
    continued_fraction,
    continued_fraction_convergents,
    continued_fraction_periodic,
    crt,
    discrete_log,
    divisor_count,
    divisor_sigma,
    divisors,
    egyptian_fraction,
    factorint,
    igcd,
    ilcm,
    integer_nthroot,
    is_primitive_root,
    is_quad_residue,
    isprime,
    jacobi_symbol,
    legendre_symbol,
    mobius,
    mod_inverse,
    multiplicity,
    n_order,
    nextprime,
    npartitions,
    nthroot_mod,
    perfect_power,
    prevprime,
    prime,
    primefactors,
    primepi,
    primerange,
    primitive_root,
    primorial,
    quadratic_residues,
    randprime,
    reduced_totient,
    solve_congruence,
    sqrt_mod,
    totient,
)

__all__ = [
    "GF",
    "QQ",
    "ZZ",
    "Element",
    "Integer",
    "LimitReached",
    "Matrix",
    "Polynomial",
    "Rational",
    "Ring",
    "Unproven",
    "Unsupported",
    "Zmod",
    "continued_fraction",
    "continued_fraction_convergents",
    "continued_fraction_periodic",
    "crt",
    "discrete_log",
    "divisor_count",
    "divisor_sigma",
    "divisors",
    "egyptian_fraction",
    "factorint",
    "igcd",
    "ilcm",
    "integer_nthroot",
    "is_primitive_root",
    "is_quad_residue",
    "isprime",
    "jacobi_symbol",
    "legendre_symbol",
    "mobius",
    "mod_inverse",
    "multiplicity",
    "n_order",
    "nextprime",
    "npartitions",
    "nthroot_mod",
    "partition",
    "perfect_power",
    "prevprime",
    "prime",
    "primefactors",
    "primepi",
    "primerange",
    "primitive_root",
    "primorial",
    "quadratic_residues",
    "randprime",
    "reduced_totient",
    "solve_congruence",
    "sqrt_mod",
    "totient",
]

# The same function under the name that SymPy gives it.
partition = npartitions

# So that Fraction and others take these for what they are.
numbers.Integral.register(Integer)
numbers.Rational.register(Rational)


def __getattr__(name: str) -> object:
    """A name that Sorrel doesn't have yet, refused by that name instead of as a missing import.

    A name with an underscore and a module of the package are no such names: Python asks for those
    itself, and takes an `AttributeError` for an answer.
    """
    if name.startswith("_") or importlib.util.find_spec(f"sorrel.{name}"):
        raise AttributeError(name)
    raise Unsupported(f"the name {name!r}, which Sorrel doesn't have")
