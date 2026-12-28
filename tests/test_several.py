"""Polynomials in several variables, next to the plainest code that can compute with them."""

import random
from fractions import Fraction
from itertools import pairwise, product
from math import prod

import pytest
from sorrel import GF, QQ, ZZ, LimitReached, Matrix, Unsupported, Zmod

PRIME = 2**61 - 1
FIELDS = [QQ, GF(7), GF(PRIME), GF(9), GF(2**127 - 1, check=False), GF(PRIME, 2)]
DOMAINS = [ZZ, *FIELDS]
over_domains = pytest.mark.parametrize("base", DOMAINS, ids=str)


def multiply(f, g):
    """The product of two dicts from exponents to coefficients."""
    answer = {}
    for (a, x), (b, y) in product(f.items(), g.items()):
        monomial = tuple(i + j for i, j in zip(a, b, strict=True))
        answer[monomial] = answer.get(monomial, 0) + x * y
    return answer


def value(f, at):
    """The value of a polynomial, one term after the other."""
    return sum(c * prod(x**e for x, e in zip(at, a, strict=True)) for a, c in f.items())


def dicts(seed, count, base=ZZ, largest=(3, 2, 4)):
    """Random polynomials as dicts, with few terms and with many."""
    draw = random.Random(seed)
    below = 30 if base == QQ else 1

    def term():
        c = draw.choice([-1, 1]) * draw.getrandbits(draw.choice([1, 3, 62, 70]))
        exponents = tuple(draw.randint(0, e) for e in largest)
        return exponents, Fraction(c, draw.randint(1, below)) if base == QQ else c

    return [dict(term() for _ in range(draw.choice([0, 1, 2, 4, 9]))) for _ in range(count)]


@pytest.mark.parametrize("base", [*DOMAINS, Zmod(12), Zmod(10**30)], ids=str)
def test_products_sums_and_values(base):
    ring = base["x", "y", "z"]
    some = dicts(1, 10, base)
    for f in some:
        p, at = ring(f), (2, -3, 5)
        assert p(*at) == base(value(f, at)) and -p + p == 0
        assert dict(p) == {a: base(c) for a, c in f.items() if base(c)}
        assert p == ring(p.terms()) and len(p) == len(p.coefficients()) == len(p.monomials())
        for g in some[:5]:
            q = ring(g)
            assert p * q == ring(multiply(f, g))
            total = {a: f.get(a, 0) + g.get(a, 0) for a in {**f, **g}}
            assert p + q == ring(total) and p + q - q == p
    f = ring(some[3])
    assert f**3 == f * f * f and f**0 == 1


def test_the_order_of_the_terms():
    keys = {
        "lex": lambda a: a,
        "grlex": lambda a: (sum(a), a),
        "grevlex": lambda a: (sum(a), [-e for e in reversed(a)]),
    }
    for order, key in keys.items():
        ring = ZZ.poly_ring("x", "y", "z", order=order)
        f = ring({a: 1 for a in product(range(4), repeat=3)})
        assert f.monomials() == sorted(f.monomials(), key=key, reverse=True)
        assert (ring.monomial_order, f.LM(), f.LC(), f.LT()) == (
            order,
            (3, 3, 3),
            1,
            ((3, 3, 3), 1),
        )
        assert ring == ZZ.poly_ring("x", "y", "z", order=order) and hash(ring) == hash(ring)
    assert ZZ.poly_ring("x", "y") == ZZ["x", "y"] != ZZ["y", "x"]
    with pytest.raises(ValueError, match="none of lex, grlex and grevlex"):
        ZZ.poly_ring("x", order="random")


def test_what_gets_printed_can_be_read_again():
    names = {"QQ": QQ, "GF": GF, "ZZ": ZZ}
    for base in [ZZ, QQ, GF(7)]:
        ring = base.poly_ring("x", "y", "z", order="grevlex")
        assert eval(repr(ring), names) == ring
        names.update(zip("xyz", ring.gens(), strict=True))
        for f in dicts(2, 10, base):
            p = ring(f)
            assert eval(repr(p), names) == p
    x, y = QQ["x", "y"].gens()
    f = x**2 * y + 3 * y - QQ(1, 2)
    assert (str(f), repr(f)) == ("x**2*y + 3*y - 1/2", "x**2*y + 3*y - QQ(1, 2)")
    assert (str(0 * x), repr(-x), repr(x - x + 1)) == ("0", "-x", "1")
    assert repr(QQ.poly_ring("x")) == 'QQ["x",]' and QQ["x",] != QQ["x"]


@over_domains
def test_division(base):
    ring = base["x", "y", "z"]
    some = [ring(f) for f in dicts(3, 12, base)]
    for f, g in product(some, filter(bool, some)):
        assert f * g / g == f and divmod(f, g) == f.div(g) == (f // g, f % g)
        quotient, rest = f.div(g)
        assert quotient * g + rest == f
        if base != ZZ:
            highest = g.LM()
            assert not any(all(map(int.__ge__, a, highest)) for a in rest.monomials())
    f, g, h = [f for f in some if f][-3:]
    quotients, rest = f.div([g, h])
    assert quotients[0] * g + quotients[1] * h + rest == f
    with pytest.raises(ValueError, match="multiple"):
        ring(1) / ring.gens()[0]
    with pytest.raises(ZeroDivisionError):
        f.div(ring(0))


@over_domains
def test_division_in_one_variable(base):
    ring = base["x", "y", "z"]
    y = ring.gens()[1]
    for f, g in pairwise(dicts(12, 30, base)):
        f, g = ring(f), ring(g)
        if not g:
            continue
        quotient, rest = f.div_in(g, y)
        assert quotient * g + rest == f
        a, b = f.degree(y), g.degree(y)
        quotient, rest = f.pdiv(g, y)
        top = g.coeff_wrt(y, b)
        assert quotient * g + rest == f * top ** max(a - b + 1, 0)
        assert not rest or rest.degree(y) < max(b, 1)


def test_shifts_with_a_common_factor():
    x, y = QQ["x", "y"].gens()
    draw = random.Random(13)
    for _ in range(20):
        a, b = ([draw.randint(-6, 6) for _ in range(3)] for _ in range(2))
        f, g = (prod(x + y / 2 + i for i in numbers) for numbers in (a, b))
        assert f.dispersionset(g) == {i - j for i in a for j in b if i >= j}
        assert (f * (y + 1)).dispersionset(g * (y + 1), y) == (
            {0} | {2 * (i - j) for i in a for j in b if i >= j}
        )


@over_domains
def test_common_divisors(base):
    ring = base["x", "y", "z"]
    some = map(ring, dicts(4, 21, base, (2, 1, 2)))
    # Three in a row, because all three are the same iterator.
    for f, g, h in zip(some, some, some, strict=True):
        common, a, b = (f * h).cofactors(g * h)
        assert common * a == f * h and common * b == g * h
        assert common == (g * h).gcd(f * h) and (not h or common % h == 0)
        if not common:
            continue
        assert a.gcd(b) == 1 and (base == ZZ or common.LC() == 1)
        assert (f * h).lcm(g * h).monic() == (common * a * b).monic()
        content, rest = common.content("y"), common.primitive_part("y")
        assert content * rest == common and content.degree("y") <= 0
        assert rest.content("y") == 1


def sylvester(f, g, x):
    """The matrix whose determinant is the resultant."""
    n, m = f.degree(x), g.degree(x)
    rows = [(f, n, i) for i in range(m)] + [(g, m, i) for i in range(n)]
    entry = lambda f, n, i, j: f.coeff_wrt(x, n - j + i) if 0 <= j - i <= n else 0  # noqa: E731
    return Matrix(f.ring, [[entry(*row, j) for j in range(n + m)] for row in rows])


@over_domains
def test_resultants(base):
    ring = base["x", "y", "z"]
    some = [ring(f) for f in dicts(5, 9, base, (2, 3, 1))]
    some = [f for f in some if f.degree("y") > 0]
    for f, g in pairwise(some):
        result = f.resultant(g, "y")
        assert result == sylvester(f, g, "y").det() and result.degree("y") <= 0
        chain = f.subresultants(g, "y")
        assert f in chain[:2] and g in chain[:2]
        assert (result == 0) == (f.gcd(g).degree("y") > 0)
    x, y, z = ring.gens()
    assert (x * y**2 + z * y + 1).discriminant(y) == z**2 - 4 * x


def test_degrees_coefficients_and_parts():
    x, y, z = QQ["x", "y", "z"].gens()
    f = 5 * x**2 * y + x * y**4 / 2 - 7
    assert (f.degree(), f.degree(y), f.degree("z"), f.degree(1)) == (2, 4, 0, 4)
    assert (f.degrees(), f.total_degree()) == ((2, 4, 0), 5)
    assert [(0 * x).degree(), (0 * x).total_degree(), (0 * x).degrees()] == [-1, -1, (-1,) * 3]
    assert f.coefficients() == [5, QQ(1, 2), -7] == [c for _, c in f]
    assert f[2, 1, 0] == f.coefficient(x**2 * y) == 5 and f[1, 1, 1] == 0
    assert f.coeff_wrt(y, 4) == x / 2 and f.coeff_wrt(y, 9) == 0
    assert f.homogeneous_parts() == [x * y**4 / 2, 5 * x**2 * y, QQ["x", "y", "z"](-7)]
    assert f.primitive() == (QQ(1, 2), 10 * x**2 * y + x * y**4 - 14) and f.content() == QQ(1, 2)
    assert f.derivative(y) == f.diff("y") == 5 * x**2 + 2 * x * y**3
    assert f.integral(z).diff(z) == f and f.integral(x) == f.integral()
    whole = ZZ["x", "y", "z"](10 * x * y)
    assert whole.integral(x) == 5 * x**2 * y and whole.integral(y).ring == QQ["x", "y", "z"]
    for wrong in [lambda: f.degree("t"), lambda: f.diff(3), lambda: f.degree(x + y),
                  lambda: f[1, 2], lambda: f.coefficient(2 * x)]:  # fmt: skip
        with pytest.raises(ValueError, match=r"variable|exponents|monomial"):
            wrong()


def test_values_and_substitution():
    ring = QQ["x", "y", "z"]
    x, y, z = ring.gens()
    for f in map(ring, dicts(6, 9, QQ)):
        at = [QQ(2, 3), -1, 4]
        part = f.evaluate(y, -1)
        assert part.ring == QQ["x", "z"] and part(at[0], 4) == f(*at)
        assert (
            f.evaluate({x: at[0], "z": 4})(-1)
            == f(*at)
            == f.evaluate([*zip("xyz", at, strict=True)])
        )
        assert f.evaluate([(x, 1), (y, 2)]).ring == QQ["z"] and f(1, 2) == f.evaluate({x: 1, y: 2})
        assert f.subs(y, -1) == part and f.subs(y, -1).ring == ring
        assert f.subs({x: y, y: x}).subs({x: y, y: x}) == f == f.subs(x, x + 1).subs(x, x - 1)
        assert f.subs(x, y + z)(*at) == f(at[1] + at[2], at[1], at[2])
        assert f(x + y, z, 2)(*at) == f(at[0] + at[1], at[2], 2)
    t = GF(7)["t"].gen()
    f = ZZ["x", "y"]({(2, 0): 1, (0, 1): 9})
    assert f(t, 1) == t**2 + 2 and f(t, 1).ring == GF(7)["t"] and f(GF(7)(3), 1) == 4
    assert QQ["x"].gen()(y + 1) == y + 1 and (ZZ["x"].gen() ** 2)(t + 0) == t**2
    for wrong in [lambda: f(), lambda: f(1, 2, 3), lambda: f.evaluate("x", f)]:
        with pytest.raises(TypeError, match=r"values|subs"):
            wrong()


def test_the_way_into_rings_with_more_variables():
    x, y = QQ["x", "y"].gens()
    one = ZZ["x"].gen()
    assert (one + y).ring == QQ["x", "y"] and one + y == x + y and one == x and hash(one) == hash(x)
    assert (one**2 - 1).gcd(x * y + y) == x + 1 and (one * 2).lcm(y) == x * y
    assert (one**2 - y).ring == QQ["x", "y"] and (one - 2).resultant(x - y) == 2 - y
    assert (x + QQ["x", "z", "y"].gens()[1]).ring == QQ["x", "z", "y"]
    assert QQ["x"](x**2 + 1) == one**2 + 1 and ZZ(x - x + 3) == 3
    assert QQ["y", "x"](x) == QQ["y", "x"].gens()[1] != x
    assert GF(7)["x", "y"](8 * x + y) == GF(7)["x", "y"].gens()[0] + GF(7)["y"].gen()
    assert Matrix([[x, 1], [y, x]]).det() == x**2 - y
    for wrong in [lambda: x + ZZ["z"].gen(), lambda: x + QQ["y", "x"].gens()[0],
                  lambda: x + ZZ.poly_ring("x", "y", order="grlex")(1)]:  # fmt: skip
        with pytest.raises(ValueError, match="no common ring"):
            wrong()
    for wrong in [lambda: QQ["x"](y), lambda: QQ(x), lambda: QQ["x", "z"](x + y)]:
        with pytest.raises(ValueError, match=r"place|constant|variable y"):
            wrong()


@pytest.mark.parametrize("base", [ZZ, QQ], ids=str)
def test_factors(base):
    ring = base["x", "y", "z"]
    some = [ring(f) for f in dicts(8, 13, base, (2, 2, 1))]
    for f, g in pairwise(p for p in some if p):
        h = f * g**2
        unit, factors = h.factor_list()
        assert unit * prod(p**e for p, e in factors) == h
        assert all(p.is_irreducible() for p, _ in factors)
        unit, parts = h.sqf_list()
        assert unit * prod(p**e for p, e in parts) == h
        assert sorted({e for _, e in parts}) == [e for _, e in parts]
        assert h.sqf_part() == prod(p for p, _ in parts)


def test_factors_as_in_sympy():
    x, y = ZZ["x", "y"].gens()
    assert (2 * y - 2 * x**2 * y).factor_list() == (-2, [(y, 1), (x - 1, 1), (x + 1, 1)])
    assert (4 * x**2 * y**2).sqf_list() == (4, [(x * y, 2)])
    assert (4 * x**2 * y**2).sqf_list(all=True) == (4, [(1, 1), (x * y, 2)])
    assert (x**2 * y + x * y).sqf_part() == x**2 * y + x * y
    zero, minus_four = ZZ["x", "y"](0), ZZ["x", "y"](-4)
    assert zero.factor_list() == (0, []) and minus_four.sqf_list() == (-4, [])
    assert zero.sqf_part() == 0 and minus_four.sqf_part() == 1 and minus_four.is_irreducible()
    assert not (x**2 * y).is_irreducible() and (x**2 + y**2).is_irreducible()
    a, b = QQ["a", "b"].gens()
    f = QQ(5, 7) * (a / 2 + b / 3) ** 2 * (a - b)
    assert f.factor_list() == (QQ(5, 252), [(a - b, 1), (3 * a + 2 * b, 2)])
    assert f.sqf_list() == (QQ(5, 28), [(a - b, 1), (a + QQ(2, 3) * b, 2)])


def test_factorization():
    x, y = ZZ["x", "y"].gens()
    f = 2 * y - 2 * x**2 * y
    factors = f.factor()
    assert repr(factors) == "-2 * y * (x - 1) * (x + 1)" and factors.product() == f
    assert (factors.unit, list(factors)) == f.factor_list() and len(factors) == 3
    a, b = QQ["a", "b"].gens()
    g = QQ(5, 7) * (a / 2 + b / 3) ** 2 * (a - b)
    assert repr(g.factor()) == "QQ(5, 252) * (a - b) * (3*a + 2*b)**2"
    assert eval(repr(g.factor()), {"a": a, "b": b, "QQ": QQ}) == g
    for number in [0, 1, -3]:
        h = ZZ["x", "y"](number)
        assert repr(h.factor()) == str(number) and h.factor().product() == h
    assert (x**2 - y**2).is_sqf() and not (x**2 * y).is_sqf() and ZZ["x", "y"](0).is_sqf()


def test_symmetric_polynomials():
    ring = ZZ["x", "y", "z"]
    x, y, z = ring.gens()
    for f in map(ring, dicts(7, 9)):
        p, rest, stand_for = f.symmetrize()
        assert [a for a, _ in stand_for] == [x, y, z]
        assert p(*(s for _, s in stand_for)) + rest == f
    f = (x + y + z) ** 4 - x * y * z
    assert f.symmetrize()[:2] == (x**4 - z, 0)


def test_what_is_refused():
    x, y = QQ["x", "y"].gens()
    for wrong in [lambda: Zmod(6)["x", "y"](1).gcd(1), lambda: pow(x, 5, y), lambda: x.lift(),
                  lambda: QQ["x", "y"]["z"], lambda: QQ["x"].gen().gcdex(y),
                  lambda: x ** (2**70), lambda: GF(7)["x", "y"](1).factor_list()]:  # fmt: skip
        with pytest.raises(Unsupported):
            wrong()
    for wrong in [lambda: QQ["x", "x"], lambda: QQ[()], lambda: QQ["x", "y"]({(1,): 1}),
                  lambda: QQ["x", "y"]({(-1, 0): 1}), lambda: ZZ["x", "y"](x / 2)]:  # fmt: skip
        with pytest.raises(ValueError, match=r"variable|exponent|integer"):
            wrong()
    for wrong in [lambda: QQ["x", "y"].gen(), lambda: x < y, lambda: QQ["x", "y"]([1, 2])]:
        with pytest.raises(TypeError):
            wrong()
    f = (x + y + 1) ** 40
    with pytest.raises(LimitReached):
        (f * (x - y)).gcd(f * (x + 2 * y), seconds=0.001)
    with pytest.raises(LimitReached):
        (f * (x - y) ** 2).factor_list(seconds=0.001)
