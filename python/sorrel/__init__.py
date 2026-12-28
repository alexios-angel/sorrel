"""Exact mathematics, fast: numbers, polynomials, matrices and formulas."""

import numbers
from typing import Any

from sorrel import _choice  # noqa: F401  # It has to come first.
from sorrel._native import (
    GF,
    QQ,
    ZZ,
    E,
    Element,
    Expr,
    Factorization,
    Gpu,
    I,
    Integer,
    LimitReached,
    Matrix,
    MPolynomial,
    Polynomial,
    Rational,
    Ring,
    Symbol,
    Unsupported,
    Zmod,
    build,
    cyclotomic_poly,
    pi,
)
from sorrel.functions import (
    Abs,
    Add,
    Function,
    Mul,
    Pow,
    S,
    SympifyError,
    UndefinedFunction,
    binomial,
    cancel,
    collect,
    converter,
    denom,
    diff,
    exp,
    expand,
    expand_mul,
    expand_multinomial,
    expand_power_base,
    expand_power_exp,
    factor,
    factor_list,
    factorial,
    fibonacci,
    fraction,
    numer,
    ordered,
    sqf,
    sqf_list,
    sqrt,
    sympify,
    together,
)
from sorrel.symbols import symbols

__all__ = [
    "GF",
    "QQ",
    "ZZ",
    "Abs",
    "Add",
    "E",
    "Element",
    "Expr",
    "Factorization",
    "Function",
    "Gpu",
    "I",
    "Integer",
    "LimitReached",
    "MPolynomial",
    "Matrix",
    "Mul",
    "Polynomial",
    "Pow",
    "Rational",
    "Ring",
    "S",
    "Symbol",
    "SympifyError",
    "UndefinedFunction",
    "Unsupported",
    "Zmod",
    "binomial",
    "build",
    "cancel",
    "collect",
    "converter",
    "cyclotomic_poly",
    "denom",
    "diff",
    "exp",
    "expand",
    "expand_mul",
    "expand_multinomial",
    "expand_power_base",
    "expand_power_exp",
    "factor",
    "factor_list",
    "factorial",
    "fibonacci",
    "fraction",
    "numer",
    "ordered",
    "pi",
    "sqf",
    "sqf_list",
    "sqrt",
    "symbols",
    "sympify",
    "together",
]

# So that Fraction and others take these for what they are.
numbers.Integral.register(Integer)
numbers.Rational.register(Rational)


def __getattr__(name: str) -> Any:
    """Let names be imported that SymPy has and Sorrel doesn't yet. Using one is refused."""
    from sorrel.later import NEEDS, Later

    if name not in NEEDS:
        raise AttributeError(f"sorrel has no {name!r}")
    return Later(name)
