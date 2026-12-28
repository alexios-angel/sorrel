"""Exact mathematics, fast: numbers, polynomials, matrices and formulas."""

import numbers

from sorrel._native import (
    GF,
    QQ,
    ZZ,
    Element,
    Integer,
    LimitReached,
    Matrix,
    MPolynomial,
    Polynomial,
    Rational,
    Ring,
    Unsupported,
    Zmod,
)

__all__ = [
    "GF",
    "QQ",
    "ZZ",
    "Element",
    "Integer",
    "LimitReached",
    "MPolynomial",
    "Matrix",
    "Polynomial",
    "Rational",
    "Ring",
    "Unsupported",
    "Zmod",
]

# So that Fraction and others take these for what they are.
numbers.Integral.register(Integer)
numbers.Rational.register(Rational)
