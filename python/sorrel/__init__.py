"""Exact mathematics, fast: numbers, polynomials, matrices and formulas."""

import numbers

from sorrel._native import (
    GF,
    QQ,
    ZZ,
    Element,
    Factorization,
    Integer,
    LimitReached,
    Matrix,
    MPolynomial,
    Polynomial,
    Rational,
    Ring,
    Unsupported,
    Zmod,
    cyclotomic_poly,
)

__all__ = [
    "GF",
    "QQ",
    "ZZ",
    "Element",
    "Factorization",
    "Integer",
    "LimitReached",
    "MPolynomial",
    "Matrix",
    "Polynomial",
    "Rational",
    "Ring",
    "Unsupported",
    "Zmod",
    "cyclotomic_poly",
]

# So that Fraction and others take these for what they are.
numbers.Integral.register(Integer)
numbers.Rational.register(Rational)
