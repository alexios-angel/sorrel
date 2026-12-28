"""Factors of polynomials, checked in a second way, and next to the answers of SymPy 1.14."""

import random
from math import prod

import pytest
from sorrel import GF, QQ, ZZ, Factorization, LimitReached, Unsupported, Zmod, cyclotomic_poly

PRIME = 2**61 - 1
FIELDS = [GF(2), GF(3), GF(7), GF(PRIME), GF(2**127 - 1, check=False), GF(4), GF(5, 3), GF(2, 20)]


def test_the_line_in_the_documentation(capsys):
    print((QQ["x"].gen() ** 4 + 4).factor())
    assert capsys.readouterr().out == "(x**2 - 2*x + 2) * (x**2 + 2*x + 2)\n"


def shown():
    """Polynomials, and how their factorisations are shown."""
    x, y = ZZ["x"].gen(), QQ["x"].gen()
    return [
        (6 * x**2 * (x + 1) ** 3, "6 * x**2 * (x + 1)**3"),
        (-(x**2) - 1, "-(x**2 + 1)"),
        (-2 * x**4 - 2 * x**3, "-2 * (x + 1) * x**3"),
        (x, "x"),
        (ZZ["x"](0), "0"),
        (ZZ["x"](-1), "-1"),
        (y**2 / 2 + y, "QQ(1, 2) * x * (x + 2)"),
        (-y / 3, "-QQ(1, 3) * x"),
        (GF(7)["x"]([2, 0, 2]), "2 * (x**2 + 1)"),
        (GF(7)["x"]([3]), "3"),
    ]


@pytest.mark.parametrize(("f", "text"), shown())
def test_shown_as_a_product(f, text):
    assert repr(f.factor()) == str(f.factor()) == text
    assert eval(text, {"x": f.ring.gen(), "QQ": QQ}) == f


def test_pasted_back_over_a_larger_field():
    a, x = GF(3, 2).gen(), GF(3, 2)["x"].gen()
    f = (a + 1) * (x - a) ** 2 * (x**2 + x + a)
    factors = f.factor()
    assert eval(repr(factors), {"a": a, "x": x}) == f
    assert factors.unit == a + 1 and repr(factors).startswith("(a + 1) * ")


def test_a_list_of_pairs():
    x = ZZ["x"].gen()
    f = 12 * (x - 1) * (x**2 + 1) ** 2
    factors = f.factor()
    assert isinstance(factors, Factorization)
    assert len(factors) == 2 and factors.unit == 12
    assert list(factors) == [(x - 1, 1), (x**2 + 1, 2)] == f.factor_list()[1]
    assert factors[0] == (x - 1, 1) and factors[-1] == (x**2 + 1, 2)
    assert factors[1:] == [(x**2 + 1, 2)]
    assert factors.product() == f and ZZ["x"](7).factor().product() == 7
    with pytest.raises(IndexError):
        factors[2]
    assert f.factor_list() == (12, [(x - 1, 1), (x**2 + 1, 2)])


def coefficient(base, draw):
    """A random number of a ring, small over ZZ and QQ."""
    if base.order() is None:
        return draw.randint(-20, 20)
    p = base.characteristic()
    if base.order() == p:
        return draw.randrange(p)
    return base([draw.randrange(p) for _ in range(base.modulus.degree())])


def random_poly(ring, draw, degree):
    """A polynomial of this degree with 1 as its highest coefficient."""
    return ring([coefficient(ring.base, draw) for _ in range(degree)] + [1])


def frobenius_degrees(f):
    """The degrees of the factors of a square-free polynomial over a finite field with q numbers,
    found in another way: the factors of degree d divide x**(q**d) - x, and those of lower degrees
    are gone by then."""
    x, q = f.ring.gen(), f.ring.base.order()
    rest, power, degree, found = f.monic(), x % f, 0, []
    while rest.degree() > 0:
        degree += 1
        power = pow(power, q, f)
        common = rest.gcd(power - x)
        found += [degree] * (common.degree() // degree)
        rest //= common
    return found


def random_product(ring, draw, count, exponents):
    """A product of so many random polynomials to random powers, times a number."""
    factors = [random_poly(ring, draw, draw.randint(1, 6)) for _ in range(count)]
    unit = ring(coefficient(ring.base, draw) or 1)
    return prod((g ** draw.choice(exponents) for g in factors), start=unit)


@pytest.mark.parametrize("field", FIELDS, ids=str)
def test_random_products_over_finite_fields(field):
    ring, draw = field["x"], random.Random(str(field))
    for _ in range(12):
        f = random_product(ring, draw, draw.randint(0, 5), [1, 1, 2, 3])
        unit, factors = f.factor_list()
        assert unit * prod((g**e for g, e in factors), start=ring(1)) == f
        assert all(g.LC() == 1 and g.degree() > 0 for g, _ in factors)
        distinct = prod((g for g, _ in factors), start=ring(1))
        assert distinct.gcd(distinct.diff()) == 1
        assert frobenius_degrees(distinct) == sorted(g.degree() for g, _ in factors)
        if field.order() == field.characteristic():
            keys = [(g.degree(), e, [int(c.lift()) for c in reversed(g.coefficients())])
                    for g, e in factors]  # fmt: skip
            assert keys == sorted(keys)


def eisenstein(draw):
    """A polynomial over ZZ without factors, since Eisenstein's criterion holds for a prime p."""
    p, degree = draw.choice([2, 3, 5]), draw.randint(1, 6)
    lower = [p * draw.randint(-5, 5) for _ in range(degree)]
    lower[0] = p * draw.choice([n for n in range(-7, 8) if n % p])
    top = draw.choice([n for n in range(1, 9) if n % p])
    g = ZZ["x"]([*lower, top])
    return g.primitive()[1]


def order(pair):
    """The order of SymPy: by degree, by exponent, and by the coefficients from the highest."""
    g, exponent = pair
    return g.degree(), exponent, g.to_ints()[::-1]


def known(draw):
    """A product of polynomials known to have no factors, and its factorisation in SymPy's words."""
    chosen = {}
    for _ in range(draw.randint(0, 4)):
        g = eisenstein(draw) if draw.random() < 0.7 else cyclotomic_poly(draw.randint(1, 30))
        chosen[g] = chosen.get(g, 0) + draw.randint(1, 3)
    pairs = sorted(chosen.items(), key=order)
    unit = draw.choice([1, -1, 2, -6, 35])
    return unit * prod((g**e for g, e in pairs), start=ZZ["x"](1)), (unit, pairs)


def test_known_factors_over_the_integers():
    draw = random.Random(5)
    for _ in range(200):
        f, (unit, pairs) = known(draw)
        assert f.factor_list() == (unit, pairs), f
        fractions = QQ["x"](f) / 6
        expected = (QQ(unit, 6), [(QQ["x"](g), e) for g, e in pairs])
        assert fractions.factor_list() == expected, f
        assert f.is_irreducible() == (len(pairs) == 1 and pairs[0][1] == 1)


def test_square_free_parts_as_in_sympy():
    x, y, z, t = ZZ["x"].gen(), QQ["x"].gen(), GF(7)["x"].gen(), GF(3)["x"].gen()
    assert (2 * (x - 1) ** 2 * (x + 1) ** 3).sqf_list() == (2, [(x - 1, 2), (x + 1, 3)])
    assert (x**3 * (x + 1)).sqf_list() == (1, [(x + 1, 1), (x, 3)])
    assert (-((3 * x + 2) ** 2) * (x - 5)).sqf_list() == (-1, [(x - 5, 1), (3 * x + 2, 2)])
    assert ((3 * y + 2) ** 2 * (y - 5) / 7).sqf_list() == (
        QQ(9, 7),
        [(y - 5, 1), (y + QQ(2, 3), 2)],
    )
    assert (2 * y**2 / 3 + y).sqf_list() == (QQ(2, 3), [(y**2 + QQ(3, 2) * y, 1)])
    assert (2 * z**3 - 2).sqf_list() == (2, [(z**3 - 1, 1)])
    assert ((t - 1) ** 3 * (t + 1) ** 3).sqf_list() == (1, [(t**2 - 1, 3)])
    assert ZZ["x"](0).sqf_list() == (0, []) and ZZ["x"](5).sqf_list() == (5, [])
    assert (2 * x**2 + 4).sqf_part() == x**2 + 2 and (y**2 / 2).sqf_part() == y
    assert (-((3 * x + 2) ** 2) * (x - 5)).sqf_part() == 3 * x**2 - 13 * x - 10
    assert (2 * (z + 1) ** 2).sqf_part() == z + 1
    assert ZZ["x"](0).sqf_part() == 0 and ZZ["x"](5).sqf_part() == 1
    assert [f.is_sqf() for f in [ZZ["x"](0), ZZ["x"](3), x**2, x**2 - 1, 4 * x + 4]] == [
        True, True, False, True, True]  # fmt: skip
    assert not (t**3 + 1).is_sqf() and (t**3 + t + 1).is_sqf()


def every_number(field):
    """All numbers of a small finite field."""
    p = field.characteristic()
    if field.order() == p:
        return [field(n) for n in range(p)]
    k = field.modulus.degree()
    return [field([n // p**i % p for i in range(k)]) for n in range(field.order())]


def roots_by_trying(f):
    """The roots of a polynomial over a small finite field, by trying every number."""
    x, found = f.ring.gen(), {}
    for r in every_number(f.ring.base):
        multiplicity = 0
        while f % (x - r) ** (multiplicity + 1) == 0:
            multiplicity += 1
        if multiplicity:
            found[r] = multiplicity
    return found


@pytest.mark.parametrize("field", [GF(2), GF(7), GF(4), GF(5, 3)], ids=str)
def test_roots_against_every_number(field):
    ring, draw = field["x"], random.Random(str(field))
    for _ in range(30):
        f = random_product(ring, draw, draw.randint(1, 5), [1, 2, 3])
        assert f.roots() == roots_by_trying(f), f


def test_roots_as_in_sympy():
    x, y, z = ZZ["x"].gen(), QQ["x"].gen(), GF(7)["x"].gen()
    assert (2 * (x - 1) ** 2 * (x + 3)).roots() == {-3: 1, 1: 2}
    assert list((2 * (x - 1) ** 2 * (x + 3)).roots()) == [-3, 1]
    assert (2 * y - 1).roots() == {QQ(1, 2): 1} and (2 * x - 1).roots() == {}
    assert (z**2 * (z - 3)).roots() == {0: 2, 3: 1}
    assert ZZ["x"](5).roots() == {}
    with pytest.raises(ValueError, match="root"):
        ZZ["x"](0).roots()


def divisors(n):
    """The numbers that divide n."""
    return [d for d in range(1, n + 1) if n % d == 0]


def test_cyclotomic_polynomials():
    x = ZZ["x"].gen()
    for n in range(1, 80):
        assert prod(cyclotomic_poly(d) for d in divisors(n)) == x**n - 1
        phi = cyclotomic_poly(n)
        assert phi.is_cyclotomic() and QQ["x"](phi).is_cyclotomic()
        assert not (phi + 3 * x).is_cyclotomic() and not (-phi).is_cyclotomic()
        assert not (phi * (x + 2)).is_cyclotomic()
    assert [f.is_cyclotomic() for f in [ZZ["x"](1), x, ZZ["x"](0), x**2 + 2]] == [False] * 4
    assert not (QQ["x"].gen() ** 2 / 2 + 1).is_cyclotomic()
    assert cyclotomic_poly(6, "t") == ZZ["t"]([1, -1, 1])
    with pytest.raises(ValueError, match="first"):
        cyclotomic_poly(0)
    with pytest.raises(ValueError, match="name"):
        cyclotomic_poly(6, "1x")
    with pytest.raises(LimitReached, match="memory"):
        cyclotomic_poly(2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23, megabytes=1)


def test_irreducible_over_the_integers_and_the_fractions():
    x, y = ZZ["x"].gen(), QQ["x"].gen()
    assert [f.is_irreducible() for f in [x**2 - 2, x**2 - 1, 2 * x + 2, x**4 + 4]] == [
        True, False, True, False]  # fmt: skip
    assert [f.is_irreducible() for f in [ZZ["x"](2), ZZ["x"](0), y**2 / 3 - 2]] == [
        False, False, True]  # fmt: skip


def test_what_is_missing_is_refused_by_name():
    x = Zmod(12)["x"].gen()
    for call in [x.factor, x.factor_list, x.sqf_list, x.sqf_part, x.is_sqf, x.roots,
                 x.is_cyclotomic, x.is_irreducible]:  # fmt: skip
        with pytest.raises(Unsupported, match=r'Zmod\(12\)\["x"\]'):
            call()
    with pytest.raises(Unsupported, match=r'cyclotomic polynomials in GF\(7\)\["x"\]'):
        GF(7)["x"].gen().is_cyclotomic()
