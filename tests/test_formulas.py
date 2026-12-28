"""Factors and quotients of formulas, and the way from formulas to polynomials and back."""

import random
from math import prod

import pytest
from sorrel import (
    GF,
    QQ,
    ZZ,
    Function,
    Symbol,
    Unsupported,
    cancel,
    expand,
    factor,
    factor_list,
    sqf,
    sqf_list,
    symbols,
)
from sorrel._native import (
    polynomial_expression,
    polynomial_ring,
    read_polynomials,
    with_places,
)

x, y, z = symbols("x y z")


def random_sum(draw, variables=(x, y)):
    """A small polynomial that isn't 0."""
    terms = [draw.randint(-4, 4) * v**e for v in variables for e in range(3)]
    return sum(terms) + 9 * x**3


def test_factors_multiplied_give_the_formula():
    draw = random.Random(3)
    for _ in range(60):
        f = expand(random_sum(draw) * random_sum(draw) ** draw.randint(1, 2))
        assert expand(factor(f)) == f
        for unit, factors in factor_list(f), sqf_list(f):
            assert expand(unit * prod(g**exponent for g, exponent in factors)) == f


def test_quotients_keep_their_value():
    draw = random.Random(4)
    for _ in range(40):
        common, f, g = (random_sum(draw) for _ in range(3))
        quotient = cancel(expand(f * common) / expand(g * common))
        above, below = quotient.fraction()
        assert expand(above * g - below * f) == 0
        assert below.has(x) and expand(below) == below


@pytest.mark.parametrize(
    ("found", "right"),
    [
        (factor(x**2 * y - y, y), "y*(x**2 - 1)"),
        (factor((x**2 + 2 * x + 1) ** y, deep=True), "((x + 1)**2)**y"),
        (factor(1 / x + x * y / y**2, fraction=False), "x/y + 1/x"),
        (factor(6), "6"),
        (sqf(x**3 - x**2 - x + 1), "(x - 1)**2*(x + 1)"),
        (factor_list((x**2 - 1) / (2 * x), frac=True), "(1/2, [(x - 1, 1), (x + 1, 1)], [(x, 1)])"),
        (cancel((x**2 - 1, 2 - 2 * x), x), "(1, -x - 1, 2)"),
        (cancel((x**2 - 1, 2 - 2 * x)), "(1, x**2 - 1, 2 - 2*x)"),
    ],
)
def test_answers_of_sympy(found, right):
    def shown(a):
        if isinstance(a, (tuple, list)):
            inside = ", ".join(map(shown, a))
            return f"({inside})" if isinstance(a, tuple) else f"[{inside}]"
        return str(a)

    assert shown(found) == right


def test_what_cannot_be_done_is_refused():
    with pytest.raises(ValueError, match="a polynomial expected"):
        factor_list(1 / x)
    with pytest.raises(Unsupported, match="modulus"):
        factor(x**2 + 1, modulus=5)
    with pytest.raises(Unsupported, match="gaussian"):
        factor(x**2 + 1, gaussian=True)
    with pytest.raises(Unsupported, match="extension"):
        factor(x**2 + 1, extension=[2])
    with pytest.raises(ZeroDivisionError):
        cancel((x, expand((x + 1) ** 2) - x**2 - 2 * x - 1), x)
    with pytest.raises(ValueError, match="is a number, and no generator"):
        factor(x, 3)


def test_formulas_become_polynomials_and_come_back():
    f = Function("f")
    gens, (p, q) = read_polynomials([x**2 * f(y) / 2 + 3, x + f(y)], (x,))
    assert gens == (x, f(y))
    assert p.ring == q.ring == polynomial_ring(QQ, (x, f(y)))
    assert polynomial_expression(p, gens, 1) == x**2 * f(y) / 2 + 3
    gens, (p,) = read_polynomials([(x + 1) ** 3], ())
    assert (gens, p.ring) == ((x,), ZZ["x"])
    assert polynomial_expression(p, gens, 1) == expand((x + 1) ** 3)
    assert polynomial_expression(GF(7)["x"]([6, 3]), (x,), 1) == 3 * x - 1


def test_variables_are_told_apart_by_their_place():
    p = Symbol("x", positive=True)
    gens, (f,) = read_polynomials([x + 2 * p], (x, p))
    assert gens == (x, p)
    assert polynomial_expression(f, gens, 2) == x + 2 * p
    ring = polynomial_ring(ZZ, (x, y, z))
    moved = with_places(ZZ["x", "y"]({(1, 0): 5, (0, 2): 7}), [2, 0], ring)
    assert moved == ring({(0, 0, 1): 5, (2, 0, 0): 7})
    assert with_places(ZZ["x"]([1, 0, 4]), [1], ring) == ring({(0, 0, 0): 1, (0, 2, 0): 4})
    with pytest.raises(ValueError, match="has no place"):
        with_places(ring({(1, 0, 0): 1}), [None, 0, 1], ZZ["x", "y"])
