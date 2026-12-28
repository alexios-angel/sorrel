"""Rings, the way from one to another, and what gets printed."""

import random
from fractions import Fraction
from itertools import product
from typing import Any

import pytest
import sorrel
from sorrel import GF, QQ, ZZ, Element, Matrix, Unsupported, Zmod

LARGE = 2**127 - 1


def rings():
    """One of every kind."""
    return [
        ZZ,
        QQ,
        Zmod(12),
        Zmod(2**64 - 1),
        Zmod(10**30),
        GF(7),
        GF(2**61 - 1),
        GF(LARGE, check=False),
        GF(2, 8),
        GF(3, 5, name="t"),
        GF(1_000_003, 4),
        GF(LARGE, 2, check=False),
        GF(5, 2, modulus=[2, 0, 1]),
    ]


def samples(ring, seed=0):
    """Some elements, with fractions and variables where there are any."""
    draw = random.Random(seed)
    numbers = [0, 1, -1, 5, draw.getrandbits(40), -draw.getrandbits(200)]
    elements = [ring(n) for n in numbers]
    if ring == QQ or ring == QQ["x"]:
        elements += [QQ(1, 2), QQ(-7, 3)]
    if ring.characteristic() and not ring.is_field:
        return elements
    if ring not in (ZZ, QQ, GF(7), GF(2**61 - 1), GF(LARGE, check=False)):
        a = ring.gen()
        elements += [a, a**3 - 2 * a + 1, -a]
    return elements


def names():
    """What somebody has after `from sorrel import *`, and a variable."""
    return {**vars(sorrel), "x": ZZ["x"].gen()}


@pytest.mark.parametrize("ring", rings(), ids=str)
def test_what_is_printed_can_be_pasted_back(ring):
    assert eval(repr(ring), names()) == ring
    assert eval(repr(ring["x"]), names()) == ring["x"]
    for a in samples(ring):
        again = eval(repr(a), names())
        assert again == a
        assert not isinstance(again, Element) or again.ring == a.ring or ring == QQ
    x = ring["x"].gen()
    variables = {**names(), "x": x}
    if ring.characteristic() and ring.is_field and ring.order() != ring.characteristic():
        variables |= {"a": ring.gen(), "t": ring.gen()}
    for a in samples(ring)[1:]:
        f = a * x**3 - x + a
        assert eval(repr(f), variables) == f


@pytest.mark.parametrize("ring", rings(), ids=str)
def test_laws(ring):
    elements = samples(ring, 1)
    for a in elements:
        assert (a + 0, a * 1, a - a, a * 0, 0 - -a, +a) == (a, a, 0, 0, a, a)
        assert (a**0, a**1, a**2, a**5) == (1, a, a * a, a * a * a * a * a)
    for a, b in product(elements, repeat=2):
        assert (a + b, a * b, a - b) == (b + a, b * a, -(b - a))
        assert (a == b) == (a - b == 0)
        assert a != b or hash(a) == hash(b)
        if ring.is_field and b:
            assert a / b * b == a and b**-1 == 1 / b
        assert all((a + b) * c == a * c + b * c for c in elements[:4])


def test_numbers_modulo_n_are_like_pythons():
    draw = random.Random(2)
    for n in [1, 2, 7, 12, 2**63 - 25, 2**64 - 1, 2**64 + 13, 10**40]:
        ring = Zmod(n)
        for _ in range(20):
            a, b = draw.getrandbits(150), -draw.getrandbits(150)
            x, y = ring(a), ring(b)
            assert [int(z) for z in (x + y, x - y, x * y, -x)] == [
                z % n for z in (a + b, a - b, a * b, -a)
            ]
            assert int(x ** draw.getrandbits(80)) >= 0
            exponent = draw.getrandbits(100)
            assert int(x**exponent) == pow(a, exponent, n)


def test_finite_fields_have_the_right_size():
    assert (GF(9), GF(3**50).order()) == (GF(3, 2), 3**50)
    assert GF(3, 1) == GF(3) and GF(2**16) == GF(2, 16)
    for field in [GF(9), GF(2, 8), GF(101, 3)]:
        a = field.gen()
        assert a ** field.order() == a
        assert field.modulus(a) == 0
        assert a.lift()(a) == a
    for wrong in [1, 6, 0, -7, 2**64 + 1, 15**3]:
        with pytest.raises((ValueError, Unsupported)):
            GF(wrong)
    assert GF(LARGE) == GF(LARGE, check=False)
    with pytest.raises(Unsupported, match="check=False"):
        GF(2 * (2**170 + 49) * (2**171 + 46229) + 1)
    with pytest.raises(ValueError, match="not a prime"):
        GF(LARGE + 2, check=False)


def test_a_modulus_has_to_fit():
    x = GF(5)["x"].gen()
    assert GF(5, 2, modulus=x**2 + 2) == GF(5, 2, modulus=[2, 0, 1])
    for wrong in [x**2 - 1, x**3 + x + 1, [1], [0, 0, 1]]:
        with pytest.raises(ValueError, match=r"modulus|factor"):
            GF(5, 2, modulus=wrong)


def test_the_way_from_one_ring_to_another():
    x = ZZ["x"].gen()
    assert (x + QQ(1, 2)).ring == QQ["x"]
    assert (x + GF(7)(3)).ring == GF(7)["x"]
    assert (GF(3)(2) + GF(9).gen()).ring == GF(9)
    assert GF(7)(QQ(1, 2)) == 4 and GF(7)(Fraction(1, 2)) == 4
    assert ZZ(GF(7)(10)) == 3 and ZZ(QQ(4, 2)) == 2
    assert Zmod(5)(Zmod(10)(7)) == 2 and QQ(QQ["x"](3)) == 3
    assert GF(7)["x"](x**2 + 10) == GF(7)["x"]([3, 0, 1])
    for wrong in [lambda: ZZ(QQ(1, 2)), lambda: GF(7)(QQ(1, 7)), lambda: Zmod(10)(Zmod(5)(2)),
                  lambda: ZZ(x), lambda: QQ["y"](x)]:  # fmt: skip
        with pytest.raises(ValueError, match=r"place|integer|constant"):
            wrong()
    for wrong in [lambda: GF(7)(1) + GF(5)(1), lambda: GF(7)(1) + QQ(1, 2),
                  lambda: Zmod(6)(1) * GF(7)(1), lambda: GF(2)(1) + GF(9).gen(),
                  lambda: GF(4).gen() * GF(3)(1)]:  # fmt: skip
        with pytest.raises(ValueError, match="no common ring"):
            wrong()


def test_equal_values_of_different_rings():
    x = ZZ["x"].gen()
    assert (GF(7)(3) == 3, GF(7)(3) == 10, GF(7)(3) == GF(5)(3)) == (True, True, False)
    assert x == QQ["x"].gen() and hash(x) == hash(QQ["x"].gen())
    assert (ZZ(3) == "3", ZZ(3) != "3", ZZ(3) == None) == (False, True, False)  # noqa: E711
    assert (ZZ(1) == 1.0, ZZ(1) != 1.0) == (False, True)
    assert ZZ["x"](3) == 3 and hash(ZZ["x"](3)) == hash(3)


def test_what_is_refused():
    x = QQ["x"].gen()
    for wrong in [lambda: x ^ 2, lambda: 2 ^ x, lambda: ZZ(2) ^ 3, lambda: GF(7)(3) ^ 2]:
        with pytest.raises(TypeError, match=r"a \*\* b"):
            wrong()
    # A type that hides from the type checker what is wrong here.
    half: Any = 0.5
    for wrong in [lambda: x + half, lambda: half * x, lambda: QQ(half), lambda: ZZ(1) < half,
                  lambda: QQ["x"]([1, half]), lambda: Matrix([[1, half]]),
                  lambda: x(half)]:  # fmt: skip
        with pytest.raises(TypeError, match=r"rounded number.*QQ\(1, 2\)"):
            wrong()
    with pytest.raises(TypeError, match=r"Write 3 instead"):
        ZZ(6 * half)
    with pytest.raises(Unsupported, match=r'Write QQ\["x", "y"\] instead'):
        QQ["x"]["y"]
    with pytest.raises(ValueError, match="one that has all variables"):
        x + QQ["y"].gen()
    with pytest.raises(Unsupported, match="exponent 1/2"):
        GF(7)(2) ** QQ(1, 2)
    with pytest.raises(TypeError, match="no order"):
        assert GF(7)(1) < GF(7)(2)
    for wrong in ["", "2x", "x y", "x+1"]:
        with pytest.raises(ValueError, match="variable"):
            QQ[wrong]


def test_questions_about_a_ring():
    assert (GF(3, 2).characteristic(), GF(3, 2).order(), QQ.order()) == (3, 9, None)
    assert (QQ["x"].base, QQ["x"].variable, QQ["x"].is_field) == (QQ, "x", False)
    assert [ring.is_field for ring in (ZZ, QQ, GF(7), Zmod(7), GF(4))] == [
        False,
        True,
        True,
        False,
        True,
    ]
    with pytest.raises(TypeError, match="no variable"):
        ZZ.gen()
    for name in ["base", "variable", "modulus"]:
        assert not hasattr(ZZ, name)
    assert len({ZZ, QQ, GF(7), GF(7), ZZ["x"], ZZ["y"]}) == 5
