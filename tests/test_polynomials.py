"""Polynomials, next to the plainest code that can compute with them."""

import random
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import pairwise, product
from math import prod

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


def small(draw, degree, base=QQ):
    """A polynomial of this degree with short coefficients."""
    numbers = [draw.choice([-3, -2, -1, 1, 2, 5]) for _ in range(degree + 1)]
    below = [draw.randint(1, 3) if base == QQ else 1 for _ in numbers]
    return base["x"]([Fraction(a, b) for a, b in zip(numbers, below, strict=True)])


def test_a_polynomial_of_a_polynomial():
    draw = random.Random(41)
    for _ in range(25):
        f = small(draw, draw.randint(2, 3))(small(draw, draw.randint(2, 4)))
        parts = f.decompose()
        assert len(parts) > 1
        assert all(g.degree() > 1 for g in parts)
        assert reduce(lambda f, g: f(g), parts) == f
    assert (ZZ["x"].gen() ** 2 + 1).decompose() == [ZZ["x"]([1, 0, 1])]


def test_quotients_in_the_place_of_the_variable():
    draw = random.Random(42)
    for base, other in [(ZZ, ZZ), (QQ, QQ), (ZZ, QQ), (QQ, ZZ)]:
        for _ in range(10):
            f, p, q = small(draw, 4, base), small(draw, 2, other), small(draw, 1, other)
            g = f.transform(p, q)
            assert all(g(a) == q(a) ** 4 * f(QQ(p(a)) / q(a)) for a in range(-5, 6) if q(a))


def test_the_inverse_of_a_power_series():
    draw = random.Random(43)
    for base in [ZZ, QQ, GF(7), GF(PRIME)]:
        for n in [1, 2, 7, 40]:
            f = base["x"]([1, *(draw.randint(-9, 9) for _ in range(12))])
            rest = f * f.revert(n) - 1
            assert f.revert(n).degree() < n
            assert not rest or min(i for i, c in enumerate(rest.coefficients()) if c) >= n


def test_factors_of_a_factorial():
    x = QQ["x"].gen()
    draw = random.Random(44)
    for _ in range(15):
        f = prod(((x + draw.randint(-4, 4)) for _ in range(6)), start=QQ["x"](QQ(5, 2)))
        factors = f.gff_list()
        assert prod(g(x - i) for g, k in factors for i in range(k)) * f.LC() == f


def changes(polynomials, at):
    """How often the values of these polynomials change their sign."""
    values = [v for f in polynomials if (v := f(at))]
    return sum(a * b < 0 for a, b in pairwise(values))


def test_real_roots():
    x = QQ["x"].gen()
    draw = random.Random(45)
    for _ in range(25):
        roots = Counter(Fraction(draw.randint(-9, 9), draw.randint(1, 4)) for _ in range(5))
        f = prod(((x - a) ** k for a, k in roots.items()), start=(3 * x**2 + 1) / 7)
        found = f.intervals(eps=Fraction(1, 50), sup=2)
        expected = sorted((a, k) for a, k in roots.items() if a <= 2)
        assert [k for _, k in found] == [k for _, k in expected]
        assert all(
            s <= a <= t < s + QQ(1, 50) for ((s, t), _), (a, _) in zip(found, expected, strict=True)
        )
        assert f.count_roots() == len(roots)
        assert f.count_roots(inf=-3) == sum(a >= -3 for a in roots)
        assert f.count_roots(sup=1) == sum(a <= 1 for a in roots)
        assert changes(f.sturm(), -100) - changes(f.sturm(), 100) == len(roots)


def test_the_length_of_an_interval_may_be_rounded():
    f = QQ["x"]([-2, 0, 1])
    ((s, t), _) = f.intervals(eps=1e-9, inf=0)[0]
    assert s**2 < 2 < t**2
    assert t - s < Fraction(1, 10**9)
    assert f.refine_root(1, 2, eps=0.5) == f.refine_root(1, 2, eps=Fraction(1, 2))
    with pytest.raises(TypeError, match=r"QQ\(1, 2\)"):
        f.intervals(inf=0.5)


@pytest.mark.parametrize("base", [GF(7), GF(9), Zmod(12)], ids=str)
def test_real_numbers_are_only_for_ordered_rings(base):
    f = base["x"]([1, 0, 1])
    for work in [f.intervals, f.count_roots, lambda: f.refine_root(0, 1), f.sturm, f.gff_list]:
        with pytest.raises(Unsupported, match="not supported: "):
            work()


def test_what_is_missing_is_refused_by_name():
    x = Zmod(12)["x"].gen()
    for call in [lambda: x.gcd(x + 1), lambda: x.gcdex(x), lambda: x.resultant(x), x.discriminant,
                 x.is_irreducible, x.primitive]:  # fmt: skip
        with pytest.raises(Unsupported, match=r'Zmod\(12\)\["x"\]'):
            call()
    with pytest.raises(TypeError, match="limits are seconds"):
        x.gcd(x, minutes=3)
