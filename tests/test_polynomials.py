"""Polynomials, next to the plainest code that can compute with them."""

import random
from fractions import Fraction
from itertools import product

import pytest
from sorrel import GF, QQ, ZZ, Unsupported, Zmod

PRIME = 2**61 - 1


def multiply(a, b):
    """The product of two lists of coefficients."""
    answer = [0] * (len(a) + len(b) - 1 if a and b else 0)
    for (i, x), (j, y) in product(enumerate(a), enumerate(b)):
        answer[i + j] += x * y
    return answer


def value(f, at):
    """The value of a polynomial, one power after the other."""
    return sum(c * at**i for i, c in enumerate(f))


def lists(seed, count, coefficient):
    """Lists of coefficients of many lengths."""
    draw = random.Random(seed)
    lengths = [0, 1, 2, 3, 8, 40, 150]
    return [[coefficient(draw) for _ in range(draw.choice(lengths))] for _ in range(count)]


def integer(draw):
    """A coefficient that may be long."""
    return draw.choice([-1, 1]) * draw.getrandbits(draw.choice([1, 20, 62, 64, 200]))


def fraction(draw):
    """A fraction that may be long."""
    return Fraction(integer(draw), draw.getrandbits(draw.choice([2, 40])) or 1)


@pytest.mark.parametrize(
    ("base", "coefficient"),
    [
        (ZZ, integer),
        (QQ, fraction),
        (GF(7), integer),
        (GF(PRIME), integer),
        (Zmod(12), integer),
        (Zmod(10**30), integer),
        (GF(2**127 - 1, check=False), integer),
    ],
    ids=lambda x: str(x) if callable(x) and not hasattr(x, "__name__") else "",
)
def test_products_sums_and_values(base, coefficient):
    ring = base["x"]
    draw = random.Random(1)
    some = lists(2, 12, coefficient)
    for f in some:
        at = coefficient(draw)
        p = ring(f)
        assert p.degree() == len(p) - 1 and p(at) == base(value(f, at))
        assert list(p) == p.coefficients() == [p[i] for i in range(len(p))]
        assert p.diff() == ring([i * c for i, c in enumerate(f)][1:])
        for g in some[:6]:
            q = ring(g)
            assert p * q == ring(multiply(f, g))
            total = [a + b for a, b in zip(f + [0] * len(g), g + [0] * len(f), strict=True)]
            assert p + q == ring(total) and p + q - q == p


def fields():
    """Runs a test over several fields, with polynomials of many lengths."""
    bases = [QQ, GF(7), GF(PRIME), GF(9), GF(2**127 - 1, check=False)]
    return pytest.mark.parametrize("base", bases, ids=str)


def pairs(base):
    """Pairs of polynomials. Over QQ they are short, because the numbers in the answers get long."""
    ring = base["x"]
    longest = 8 if base == QQ else 150
    some = [ring(f[:longest]) for f in lists(3, 8, integer)]
    return product([*some, ring([1, 1]), ring([0, 0, 1])], repeat=2)


@fields()
def test_division(base):
    for f, g in pairs(base):
        if g:
            quotient, rest = divmod(f, g)
            assert quotient * g + rest == f and rest.degree() < g.degree()
            assert f * g / g == f and (f // g, f % g) == (quotient, rest)
    one, x = base["x"](1), base["x"].gen()
    with pytest.raises(ZeroDivisionError):
        divmod(one, 0 * x)
    with pytest.raises(ValueError, match="multiple"):
        one / x


@fields()
def test_common_divisors(base):
    for f, g in pairs(base):
        common = f.gcd(g)
        assert not common or (common.LC() == 1 and f % common == 0 and g % common == 0)
        s, t, again = f.gcdex(g)
        assert s * f + t * g == again == common
        assert common * f.lcm(g) == (f * g).monic()
        assert (f.resultant(g) == 0) == (not f or not g or common.degree() > 0)


def test_over_the_integers():
    x = ZZ["x"].gen()
    f, g = 6 * (x + 1) * (2 * x - 3), 4 * (x + 1) * (x - 5)
    assert f.gcd(g) == 2 * x + 2 and f.lcm(g) == 12 * (x + 1) * (2 * x - 3) * (x - 5)
    assert (f / (x + 1)).ring == QQ["x"] and f / (2 * x - 3) == 6 * x + 6
    assert divmod(x**3 + 1, x + 2) == (x**2 - 2 * x + 4, -7)
    with pytest.raises(ValueError, match=r"QQ\[\"x\"\]"):
        divmod(x**2, 2 * x)
    assert (x**2 - 2).resultant(x**2 - 3) == 1 and (x**3 - 3 * x + 2).discriminant() == 0
    assert (-4 * x**2 + 6).primitive() == (2, -2 * x**2 + 3)
    assert f.gcdex(x)[2] == 1 and f.monic().LC() == 1
    assert (x**2 + 1)(x - 1) == x**2 - 2 * x + 2


def test_powers():
    x = GF(PRIME)["x"].gen()
    modulus = x**5 + 3 * x + 1
    power = 1
    for exponent in range(20):
        assert pow(x + 2, exponent, modulus) == power % modulus == (x + 2) ** exponent % modulus
        power *= x + 2
    assert pow(x, PRIME, x**2 - 1) == x
    assert ZZ["x"](1) ** (10**30) == 1
    with pytest.raises(Exception, match="not enough memory"):
        x ** (2**62)
    with pytest.raises(ValueError, match=r"inverse|multiple"):
        x**-1


def test_many_values_at_once():
    x = GF(PRIME)["x"].gen()
    f = (x + 5) ** 300 - x
    points = [i * i for i in range(500)]
    assert f.values(points) == [f(at) for at in points]
    assert ZZ["x"]([1, 2, 3]).values([0, 1, 10**30]) == [1, 6, 3 * 10**60 + 2 * 10**30 + 1]


def test_irreducible_polynomials():
    x = GF(2)["x"].gen()
    found = [n for n in range(2, 64) if GF(2)["x"]([n >> i & 1 for i in range(7)]).is_irreducible()]
    # The numbers whose binary digits are such polynomials: OEIS A014580.
    assert found == [2, 3, 7, 11, 13, 19, 25, 31, 37, 41, 47, 55, 59, 61]
    assert (x**8 + x**4 + x**3 + x + 1).is_irreducible()


def test_what_is_missing_is_refused_by_name():
    x = Zmod(12)["x"].gen()
    for call in [lambda: x.gcd(x + 1), lambda: x.gcdex(x), lambda: x.resultant(x), x.discriminant,
                 x.is_irreducible, x.primitive]:  # fmt: skip
        with pytest.raises(Unsupported, match=r'Zmod\(12\)\["x"\]'):
            call()
    with pytest.raises(TypeError, match="limits are seconds"):
        x.gcd(x, minutes=3)
