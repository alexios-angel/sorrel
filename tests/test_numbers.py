"""Integers and fractions, next to Python's own."""

import math
import random
from fractions import Fraction
from itertools import product

import pytest
from sorrel import QQ, ZZ, Integer, Rational

SIZES = [1, 5, 31, 62, 63, 64, 65, 130, 1000, 5000]


def whole_numbers(seed, count):
    """Numbers of all sizes, with the ones at the edges of a word."""
    draw = random.Random(seed)
    edges = [0, 1, -1, 2**63 - 1, -(2**63), 2**63, 2**64, -(2**64) + 1]
    return edges + [
        draw.choice([1, -1]) * draw.getrandbits(draw.choice(SIZES)) for _ in range(count)
    ]


def fractions(seed, count):
    """Fractions of all sizes."""
    tops, bottoms = whole_numbers(seed, count), whole_numbers(seed + 1, count)
    return [Fraction(a, b or 1) for a, b in zip(tops, bottoms, strict=True)]


def test_integers_compute_like_python():
    numbers = whole_numbers(1, 60)
    for a, b in product(numbers, numbers[::3]):
        assert (ZZ(a) + b, a - ZZ(b), ZZ(a) * ZZ(b)) == (a + b, a - b, a * b)
        assert (ZZ(a) < b, a >= ZZ(b), ZZ(a) == b, a != ZZ(b)) == (a < b, a >= b, a == b, a != b)
        assert (ZZ(a).gcd(b), ZZ(a).lcm(b)) == (math.gcd(a, b), math.lcm(a, b))
        if b:
            assert divmod(ZZ(a), b) == divmod(a, b)
            assert (a // ZZ(b), ZZ(a) % b) == (a // b, a % b)
            assert ZZ(a) / b == Fraction(a, b)


def test_fractions_compute_like_python():
    numbers = fractions(2, 40)
    for a, b in product(numbers, numbers[::3]):
        assert (QQ(a) + b, a - QQ(b), QQ(a) * QQ(b)) == (a + b, a - b, a * b)
        assert (QQ(a) < b, a >= QQ(b), QQ(a) == b) == (a < b, a >= b, a == b)
        if b:
            assert (QQ(a) / b, a / QQ(b)) == (a / b, a / b)
            assert divmod(QQ(a), b) == divmod(a, b)


def test_single_numbers_are_like_pythons():
    for n in whole_numbers(3, 100):
        x = ZZ(n)
        assert (int(x), str(x), repr(x), hash(x)) == (n, str(n), str(n), hash(n))
        assert (-x, abs(x), bool(x), x.bit_length()) == (-n, abs(n), bool(n), n.bit_length())
        assert (x << 70, x >> 3, ZZ(str(n))) == (n << 70, n >> 3, n)
        assert (x.numerator, x.denominator, type(x.numerator)) == (n, 1, int)
        assert n.bit_length() > 1023 or float(x) == float(n)
    for x in fractions(4, 100):
        y = QQ(x)
        assert (hash(y), str(y), int(y), bool(y)) == (hash(x), str(x), int(x), bool(x))
        assert (math.floor(y), math.ceil(y), math.trunc(y)) == (
            math.floor(x),
            math.ceil(x),
            math.trunc(x),
        )
        assert (y.numerator, y.denominator, abs(y), -y) == (x.numerator, x.denominator, abs(x), -x)
        assert max(abs(x), 1 / x if x else 1) > 2**1000 or float(y) == float(x)


def test_powers():
    for base, exponent in product([0, 1, -1, 2, -3, 10**30], range(6)):
        assert ZZ(base) ** exponent == base**exponent == base ** ZZ(exponent)
        if base:
            assert ZZ(base) ** -exponent == Fraction(base) ** -exponent
            assert QQ(base, 7) ** -exponent == Fraction(base, 7) ** -exponent
    assert ZZ(-1) ** (10**30 + 1) == -1


def test_powers_modulo_a_number():
    moduli = [1, 7, -7, 12, 2**64, 10**20, 2**127 - 1, -(10**20), 3 * 2**200]
    for modulus, exponent in product(moduli, [0, 1, 5, 10**25]):
        assert pow(ZZ(3), exponent, modulus) == pow(3, exponent, modulus)
        assert pow(ZZ(-6), exponent, modulus) == pow(-6, exponent, modulus)
    assert pow(ZZ(3), -1, 7) == 5


def test_zero_has_no_inverse():
    for divide in [lambda: ZZ(1) / 0, lambda: ZZ(1) // 0, lambda: QQ(1, 0), lambda: ZZ(0) ** -1]:
        with pytest.raises(ZeroDivisionError):
            divide()
    with pytest.raises(ZeroDivisionError):
        pow(ZZ(3), 2, 0)


def test_roots():
    for n, degree in product(whole_numbers(5, 40), [1, 2, 3, 7]):
        if n < 0 and degree % 2 == 0:
            continue
        root, is_exact = ZZ(n).root(degree)
        size = abs(int(root))
        assert size**degree <= abs(n) < (size + 1) ** degree
        assert is_exact == (root**degree == n)
        assert ZZ(n).is_square() == (n >= 0 and math.isqrt(n) ** 2 == n)
    with pytest.raises(ValueError, match="root"):
        ZZ(-4).root(2)


def test_the_extended_algorithm_of_euclid():
    for a, b in product(whole_numbers(5, 40), [0, -6, 12345678901234567890]):
        s, t, g = ZZ(a).gcdex(b)
        assert s * a + t * b == g == math.gcd(a, b)


def test_classes_and_pythons_own_numbers():
    assert type(ZZ(3)) is Integer and type(QQ(3)) is Rational
    assert type(ZZ(3) / 4) is Rational and type(ZZ(3) + Fraction(1, 2)) is Rational
    assert Fraction(QQ(1, 2)) == Fraction(1, 2)
    assert type(Fraction(QQ(1, 2)).numerator) is int
    assert {ZZ(5): "five", QQ(1, 2): "half"}[Fraction(1, 2)] == "half"
    assert [10, 20, 30][ZZ(1)] == 20
    assert sum([QQ(1, 2), QQ(1, 3), 1]) == Fraction(11, 6)


def test_text_with_any_number_of_digits():
    text = "7" * 100_000
    assert str(ZZ(text)) == text
    assert ZZ("-12") == -12 and QQ(" 6/-4") == Fraction(-3, 2)
    for wrong in ["", "1.5", "1e5", "0x10", "1 2", "1/2/3", "five"]:
        with pytest.raises(ValueError, match=r"number|integer"):
            QQ(wrong)


def test_numbers_that_no_memory_can_hold():
    for huge in [lambda: ZZ(2) ** 2**62, lambda: ZZ(3) ** 10**30, lambda: ZZ(1) << 2**62]:
        with pytest.raises(Exception, match="not enough memory"):
            huge()
