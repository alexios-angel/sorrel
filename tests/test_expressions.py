"""Symbols and expressions: what they do that SymPy's examples don't show."""

import random
from fractions import Fraction
from threading import Thread

import pytest
import sorrel
from sorrel import (
    GF,
    QQ,
    ZZ,
    Expr,
    Function,
    I,
    Integer,
    Rational,
    S,
    Symbol,
    SympifyError,
    Unsupported,
    collect,
    converter,
    diff,
    expand,
    pi,
    sqrt,
    symbols,
    sympify,
)

x, y, z = symbols("x y z")


def random_expression(draw, depth):
    """An expression with a few symbols, numbers and roots."""
    if depth == 0:
        return draw.choice(
            [x, y, z, pi, I, Integer(draw.randint(-9, 9)), QQ(draw.randint(1, 9), 7)]
        )
    a, b = random_expression(draw, depth - 1), random_expression(draw, draw.randrange(depth))
    how = draw.randrange(6)
    if how == 5:
        return (a + 1) ** draw.choice([2, 3, QQ(1, 2), x])
    return a / b if how == 4 and b != 0 else a * b if how > 2 else a - b if how == 2 else a + b


def test_what_is_shown_can_be_pasted_back():
    draw = random.Random(1)
    names = vars(sorrel) | {"x": x, "y": y, "z": z}
    for _ in range(3000):
        e = random_expression(draw, draw.randint(1, 4))
        again = eval(repr(e), names)
        # A number in front of a sum goes into it when it is read, which gives another form.
        assert again == e or expand(again - e) == 0, repr(e)
        assert again == sympify(str(e))


def test_numbers_of_all_kinds_go_in():
    half = Fraction(1, 2)
    assert x + half == half + x == x + QQ(1, 2) == QQ(1, 2) + x
    assert 2 * x == x * 2 == ZZ(2) * x == x * Integer(2) == x + x
    assert (3 - x, 3 / x, 3**x) == (-x + 3, 3 * x**-1, Integer(3) ** x)
    assert (x + 1) - x == 1
    assert type(x - x) is Integer
    assert type((x + half) - x) is Rational
    assert {x: 1}[Symbol("x")] == 1
    assert len({x + 1, 1 + x, x + QQ(2, 2)}) == 1


@pytest.mark.parametrize(
    "work",
    [
        lambda: x + 0.5,
        lambda: 0.5 * x,
        lambda: x**0.5,
        lambda: x.subs(x, 0.5),
        lambda: sympify(0.5),
        lambda: sympify("x + 0.5"),
    ],
)
def test_rounded_numbers_are_refused(work):
    with pytest.raises((TypeError, ValueError), match=r"QQ\(1, 2\)"):
        work()


def test_rounded_numbers_are_never_equal():
    assert x != 0.5
    assert not (x == "x" or x == None or x == [x])  # noqa: E711


@pytest.mark.parametrize("work", [lambda: x ^ 2, lambda: 2 ^ x, lambda: (x + 1) ^ y])
def test_exclusive_or_is_refused(work):
    with pytest.raises(TypeError, match=r"\*\*"):
        work()


@pytest.mark.parametrize(
    ("work", "what"),
    [
        (lambda: x < y, "inequalities"),
        (lambda: x % 2, "Mod"),
        (lambda: x // 2, "floor"),
        (lambda: pow(x, 2, 3), "modulo"),
        (lambda: Expr(), "derived"),
        (lambda: sorrel.sin(x), "sin"),
        (lambda: sorrel.oo + x, "oo"),
        (lambda: S.Infinity, "Infinity"),
        (lambda: Function("f")(x).diff(x), "derivative of the function f"),
        (lambda: expand(x, trig=True), "trig"),
        (lambda: sympify("x < y"), "<"),
        (lambda: sympify("x", convert_xor=False) and sympify("x^2", convert_xor=False), "power"),
    ],
)
def test_what_is_missing_is_refused_by_name(work, what):
    with pytest.raises(Unsupported, match=what):
        work()


def test_other_objects_are_asked_for_their_answer():
    names = ["radd", "rsub", "rmul", "rtruediv", "rpow", "rmod", "rfloordiv", "eq"]
    answer = {f"__{name}__": lambda self, other: ("asked", other) for name in names}
    other = type("Foreign", (), answer)()
    for a in [x, x + 1, ZZ(3), QQ(1, 2)]:
        answers = [a + other, a - other, a * other, a / other, a**other, a % other, a // other]
        assert answers == [("asked", a)] * 7
        assert (a == other) == ("asked", a)


def test_roots_of_numbers():
    assert ZZ(2) ** QQ(1, 2) == sqrt(2)
    assert (ZZ(8) ** QQ(1, 3), QQ(4, 9) ** QQ(-1, 2), ZZ(-4) ** QQ(1, 2)) == (2, QQ(3, 2), 2 * I)
    assert ZZ(12) ** QQ(1, 2) * sqrt(3) == 6


def test_other_rings_stay_apart():
    for other in [GF(7)(3), QQ["t"].gen()]:
        with pytest.raises(TypeError):
            x + other
        assert x != other


def test_assumptions():
    p, n = Symbol("p", positive=True), Symbol("n", integer=True)
    assert p != Symbol("p")
    assert p == Symbol("p", positive=True)
    assert sqrt(p**2) == p
    assert (p.is_positive, p.is_negative, p.is_integer, (p + 1).is_positive) == (
        True,
        False,
        None,
        True,
    )
    assert (2 * n).is_even
    assert Symbol("k", odd=True).assumptions0["integer"] is True
    with pytest.raises(ValueError, match="positive"):
        Symbol("q", positive=True, negative=True)
    with pytest.raises(AttributeError):
        _ = x.is_beautiful
    with pytest.raises(Unsupported, match="beautiful"):
        Symbol("q", beautiful=True)


def test_parts():
    e = 2 * x**2 + y - 3
    assert e.args == (-3, 2 * x**2, y) or set(e.args) == {-3, 2 * x**2, y}
    assert sum(e.args) == e
    assert e.free_symbols == {x, y}
    assert (e.has(x**2), e.has(z), e.is_number, (pi + 1).is_number) == (True, False, False, True)


def test_replacing():
    assert (x + y).subs({x: y, y: x}) == 2 * x
    assert (x + 2 * y).subs({x: y, y: x}, simultaneous=True) == 2 * x + y
    assert (x**4).subs(x**2, y) == y**2
    assert (x**4).xreplace({x**2: y}) == x**4
    assert (x / y).subs([(x, 1), (y, 2)]) == QQ(1, 2)
    with pytest.raises(ZeroDivisionError):
        (1 / x).subs(x, 0)
    with pytest.raises(TypeError):
        x.subs(1, 2, 3)


def test_derivatives():
    f = x**3 * y**2
    assert diff(f, x, 2, y) == diff(f, (x, 2), (y, 1)) == 12 * x * y
    assert (diff(x**5, x, 5), diff(x**5, x, 6), diff(f, x, 0)) == (120, 0, f)
    with pytest.raises(ValueError, match="several symbols"):
        diff(f)
    with pytest.raises(ValueError, match="not a symbol"):
        diff(f, x**2)


def test_collecting_with_a_function_from_python():
    e = x**2 * y + x**2 * z + x
    assert collect(e, x, lambda part: part.subs(y, 1)) == x**2 * (z + 1) + x
    assert collect(e, x, lambda part: part**2, evaluate=False) == {x**2: (y + z) ** 2, x: 1}
    assert collect(e, x, evaluate=False) == {x**2: y + z, x: 1}
    with pytest.raises(KeyError, match="mine"):
        collect(e, x, lambda _: {}["mine"])
    with pytest.raises(TypeError, match="not an expression"):
        collect(e, x, lambda _: None)


def test_reading_text():
    for text in ["x +", "(x", "x y", "2x", "", "x = 3", "lambda x: x", "x.y", "__import__('os')"]:
        with pytest.raises((SympifyError, Unsupported)):
            sympify(text)
    assert sympify(["1/2", {"x": "2*x"}]) == [QQ(1, 2), {x: 2 * x}]
    assert sympify("[x, y + 1]") == [x, y + 1]
    assert sympify("E*pi", locals={"E": x}) == x * pi
    with pytest.raises(SympifyError):
        sympify("x", strict=True)


def test_objects_from_other_packages():
    class Length:
        def __init__(self, n):
            self.n = n

    with pytest.raises(TypeError):
        sympify(Length(3))
    converter[Length] = lambda length: length.n * x
    try:
        assert sympify([Length(3)]) == [3 * x]
    finally:
        del converter[Length]
    setattr(Length, "_sympy_", lambda own: own.n + y)  # noqa: B010
    assert sympify(Length(4)) == y + 4


def test_ranges_of_symbols():
    assert [str(s) for s in symbols("x3:5, a(b:d)1")] == ["x3", "x4", "ab1", "ac1", "ad1"]
    assert symbols("x,") == (x,)
    assert symbols(["x", "y"]) == [x, y]
    assert symbols(r"a\ b").name == "a b"
    for wrong in ["", "x,,y", "x:", ","]:
        with pytest.raises(ValueError, match=r"name|range"):
            symbols(wrong)


def test_names_that_come_later_can_be_passed_on():
    from sorrel import Piecewise, sin

    assert repr([sin, Piecewise]) == "[sin, Piecewise]"
    with pytest.raises(AttributeError):
        _ = sorrel.no_such_name
    with pytest.raises(ImportError):
        from sorrel import no_such_name  # noqa: F401


def test_deep_expressions_are_refused_before_the_stack_ends():
    e = x
    with pytest.raises(Unsupported, match=r"deep|levels"):
        for _ in range(100_000):
            e = (e + 1) ** y
    assert len(str(e)) > 100


def test_threads_can_share_expressions():
    e, found = (x + y + z) ** 12, []
    threads = [Thread(target=lambda: found.append(e.expand())) for _ in range(4)]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join()
    assert len(found) == 4
    assert all(f == found[0] for f in found)
