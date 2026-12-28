"""SymPy's functions for numbers and expressions.

They have SymPy's names and arguments, and do nothing but hand the work to the compiled half.
"""

import re
from collections.abc import Callable, Iterable, Mapping
from typing import Any

from sorrel._native import (
    E,
    Element,
    Expr,
    I,
    Integer,
    Matrix,
    Ring,
    Unsupported,
    call_function,
    factor_lists,
    in_lowest_terms,
    pi,
    polynomial_expression,
    read_expression,
)


class SympifyError(ValueError):
    """Something can't be read as an expression."""


# What makes an expression of objects from other packages, by their class.
converter: dict[type, Callable[[Any], Any]] = {}


def _read(text: str, names: Mapping[str, Any] | None, is_exact: bool) -> Any:
    """Read an expression, or a list of them in square brackets."""
    for name, meaning in (names or {}).items():
        if callable(meaning) and re.search(rf"\b{re.escape(name)}\s*\(", text):
            raise Unsupported(f"not supported: functions such as {name} in locals")
    text = text.strip()
    is_list = text.startswith("[") and text.endswith("]")
    try:
        found = read_expression(
            f"_({text[1:-1]})" if is_list else text, dict(names or {}), is_exact
        )
    except ValueError as error:
        raise SympifyError(str(error)) from None
    return list(found.args) if is_list else found


def _converted(a: Any, again: Callable[[Any], Any]) -> Any:
    """Convert what is neither text nor Sorrel's own. `again` converts everything in a list."""
    for kind in type(a).__mro__:
        if kind in converter:
            return converter[kind](a)
    if hasattr(a, "_sympy_"):
        return a._sympy_()
    if isinstance(a, Mapping):
        return {again(k): again(v) for k, v in a.items()}
    if isinstance(a, (list, tuple, set, frozenset)):
        return type(a)(map(again, a))
    return Integer(0) + a


def sympify(
    a: Any,
    locals: Mapping[str, Any] | None = None,
    convert_xor: bool = True,
    strict: bool = False,
    rational: bool = False,
    evaluate: bool | None = None,
) -> Any:
    """Make an expression of text, of a number, or of everything in a list.

    `locals` says what some names stand for. With `rational=True` a number such as 0.1 is taken for
    1/10. Otherwise it is refused, because it is rounded. `strict=True` refuses text.

    >>> from sorrel import sympify
    >>> sympify("2*x + x/2"), sympify("a + 1", locals={"a": 4}), sympify("0.1", rational=True)
    (5*x/2, 5, QQ(1, 10))
    """
    if evaluate is False:
        raise Unsupported("not supported: evaluate=False")
    if strict and (a is None or isinstance(a, str)):
        raise SympifyError(f"{a!r} is no expression")
    if isinstance(a, str):
        if not convert_xor and "^" in a:
            raise Unsupported("not supported: ^ for something else than a power")
        return _read(a, locals, rational)
    if a is None or isinstance(a, (Expr, Element, Matrix, Ring, bool)):
        return a
    return _converted(a, lambda part: sympify(part, locals, convert_xor, strict, rational))


class _S:
    """`S(1)/3` and `S("x + 1")` are short for `sympify`. The numbers with a name are here too.

    >>> from sorrel import S
    >>> S(1)/3, S.Half, S("x + x")
    (QQ(1, 3), QQ(1, 2), 2*x)
    """

    Zero, One, NegativeOne, Half = Integer(0), Integer(1), Integer(-1), Integer(1) / 2
    Pi, Exp1, ImaginaryUnit = pi, E, I

    __call__ = staticmethod(sympify)

    def __getattr__(self, name: str) -> None:
        """Refuse infinities and sets, which SymPy has here."""
        if name.startswith("_"):
            raise AttributeError(name)
        raise Unsupported(f"not supported: S.{name}")


S = _S()


class UndefinedFunction:
    """A function of which only the name is known. `Function("f")` makes one.

    >>> from sorrel import Function, symbols
    >>> f, x = Function("f"), symbols("x")
    >>> f(x + x) + f(2*x)
    2*f(2*x)
    """

    def __init__(self, name: str) -> None:
        """Take the name."""
        self.name = name

    def __call__(self, *arguments: Any) -> Any:
        """Give the function at some arguments, which stays as it is."""
        return call_function(self.name, *arguments)

    def __eq__(self, other: object) -> bool:
        """Compare the names."""
        return isinstance(other, UndefinedFunction) and self.name == other.name

    def __hash__(self) -> int:
        """Agree with the comparison."""
        return hash(("function", self.name))

    def __repr__(self) -> str:
        """Give the name."""
        return self.name


def Function(name: str) -> UndefinedFunction:
    """Make a function of which only the name is known.

    >>> from sorrel import Function
    >>> g = Function("g")
    >>> g(3) - g(2 + 1)
    0
    """
    return UndefinedFunction(name)


def _refuse_evaluate(evaluate: bool) -> None:
    if not evaluate:
        raise Unsupported("not supported: evaluate=False")


def Add(*parts: Any, evaluate: bool = True) -> Any:
    """Add up any number of expressions.

    >>> from sorrel import Add
    >>> from sorrel.abc import x, y
    >>> Add(x, y, x, 3)
    2*x + y + 3
    """
    _refuse_evaluate(evaluate)
    return sum(map(sympify, parts), Integer(0))


def Mul(*parts: Any, evaluate: bool = True) -> Any:
    """Multiply any number of expressions.

    >>> from sorrel import Mul
    >>> from sorrel.abc import x, y
    >>> Mul(x, y, x, 3)
    3*x**2*y
    """
    _refuse_evaluate(evaluate)
    product: Any = Integer(1)
    for part in map(sympify, parts):
        product *= part
    return product


def Pow(base: Any, exponent: Any, evaluate: bool = True) -> Any:
    """Give a power.

    >>> from sorrel import Pow
    >>> from sorrel.abc import x
    >>> Pow(x, 3), Pow(2, -1)
    (x**3, QQ(1, 2))
    """
    _refuse_evaluate(evaluate)
    return sympify(base) ** sympify(exponent)


def sqrt(x: Any) -> Any:
    """Give the square root. Squares are taken out of it.

    >>> from sorrel import sqrt
    >>> sqrt(12), sqrt(-4), sqrt(2) * sqrt(8)
    (2*sqrt(3), 2*I, 4)
    """
    return call_function("sqrt", x)


def exp(x: Any) -> Any:
    """Give the power of Euler's number.

    >>> from sorrel import exp
    >>> from sorrel.abc import x
    >>> exp(x) * exp(2*x), exp(3*x).diff(x)
    (exp(3*x), 3*exp(3*x))
    """
    return call_function("exp", x)


def Abs(x: Any) -> Any:
    """Give the absolute value, as far as it is known.

    >>> from sorrel import Abs
    >>> from sorrel.abc import x
    >>> Abs(-3), Abs(-2*x)
    (3, 2*Abs(x))
    """
    return call_function("Abs", x)


def factorial(n: Any, evaluate: bool = True) -> Any:
    """Give the product of the whole numbers from 1 to n. With `evaluate=False` it stays as it is.

    >>> from sorrel import factorial
    >>> from sorrel.abc import n
    >>> factorial(20), factorial(n), factorial(2**100, evaluate=False)
    (2432902008176640000, factorial(n), factorial(1267650600228229401496703205376))
    """
    return call_function("factorial", n, evaluate=evaluate)


def binomial(n: Any, k: Any, evaluate: bool = True) -> Any:
    """Count the ways to choose k of n things.

    The upper number may be negative or a fraction.

    >>> from sorrel import QQ, binomial
    >>> binomial(49, 6), binomial(QQ(1, 2), 3)
    (13983816, QQ(1, 16))
    """
    _refuse_evaluate(evaluate)
    return call_function("binomial", n, k)


def fibonacci(n: Any, sym: Any = None) -> Any:
    """Give the n-th Fibonacci number, or with a symbol the n-th Fibonacci polynomial.

    >>> from sorrel import fibonacci
    >>> from sorrel.abc import x
    >>> [fibonacci(n) for n in range(10)], fibonacci(100), fibonacci(5, x)
    ([0, 1, 1, 2, 3, 5, 8, 13, 21, 34], 354224848179261915075, x**4 + 3*x**2 + 1)
    """
    return call_function("fibonacci", n) if sym is None else call_function("fibonacci", n, sym)


def expand(e: Any, **hints: Any) -> Any:
    """Multiply everything out, or only what the hints allow. `Expr.expand` says more.

    >>> from sorrel import expand
    >>> from sorrel.abc import x, y
    >>> expand((x + y)**3)
    x**3 + 3*x**2*y + 3*x*y**2 + y**3
    """
    return sympify(e).expand(**hints)


_NOTHING = dict.fromkeys(["mul", "multinomial", "power_base", "power_exp", "log"], False)


def expand_mul(expr: Any, deep: bool = True) -> Any:
    """Multiply sums, but leave powers alone.

    >>> from sorrel import expand_mul
    >>> from sorrel.abc import x, y
    >>> expand_mul(x*(y + (x + 1)**2))
    x*y + x*(x + 1)**2
    """
    return expand(expr, deep=deep, **(_NOTHING | {"mul": True}))


def expand_multinomial(expr: Any, deep: bool = True) -> Any:
    """Multiply out powers of sums.

    >>> from sorrel import expand_multinomial
    >>> from sorrel.abc import x, y
    >>> expand_multinomial(y*(x + 1)**2)
    y*(x**2 + 2*x + 1)
    """
    return expand(expr, deep=deep, **(_NOTHING | {"multinomial": True}))


def expand_power_base(expr: Any, deep: bool = True, force: bool = False) -> Any:
    """Take the power of a product apart, where that is right, or everywhere with `force`.

    >>> from sorrel import expand_power_base
    >>> from sorrel.abc import x, y
    >>> expand_power_base((2*x)**y), expand_power_base((x*y)**(y/2), force=True)
    (2**y*x**y, x**(y/2)*y**(y/2))
    """
    return expand(expr, deep=deep, force=force, **(_NOTHING | {"power_base": True}))


def expand_power_exp(expr: Any, deep: bool = True) -> Any:
    """Take a power apart whose exponent is a sum, if the base can't be zero.

    >>> from sorrel import expand_power_exp
    >>> from sorrel.abc import x, y
    >>> expand_power_exp(3**(y + 2)), expand_power_exp(x**(y + 2))
    (9*3**y, x**(y + 2))
    """
    return expand(expr, deep=deep, **(_NOTHING | {"power_exp": True}))


def diff(f: Any, *variables: Any, evaluate: bool = True, **limits: Any) -> Any:
    """Give a derivative.

    A number after a symbol says how many times. Without symbols there has to be only one in the
    expression.

    >>> from sorrel import diff
    >>> from sorrel.abc import x, y
    >>> diff(x**4 * y, x), diff(x**4 * y, x, 2, y), diff(1/x)
    (4*x**3*y, 12*x**2, -1/x**2)
    """
    _refuse_evaluate(evaluate)
    return sympify(f).diff(*variables, **limits)


def fraction(expr: Any, exact: bool = False) -> tuple[Any, Any]:
    """Give numerator and denominator, just as they are written.

    >>> from sorrel import fraction
    >>> from sorrel.abc import x, y
    >>> fraction(x*y/2), fraction(1/y**2)
    ((x*y, 2), (1, y**2))
    """
    return sympify(expr).fraction(exact=exact)


def numer(expr: Any) -> Any:
    """Give what is above the fraction line.

    >>> from sorrel import numer
    >>> from sorrel.abc import x
    >>> numer(2*x/3)
    2*x
    """
    return fraction(expr)[0]


def denom(expr: Any) -> Any:
    """Give what is below the fraction line.

    >>> from sorrel import denom
    >>> from sorrel.abc import x
    >>> denom(2*x/3)
    3
    """
    return fraction(expr)[1]


def together(expr: Any, deep: bool = False, fraction: bool = True, **limits: Any) -> Any:
    """Bring sums to a common denominator, without multiplying anything out.

    With `deep=True` that also happens in exponents and in the arguments of functions.

    >>> from sorrel import together
    >>> from sorrel.abc import x, y
    >>> together(1/x + 1/y), together(1/(1 + 1/x))
    ((x + y)/(x*y), x/(x + 1))
    """
    return sympify(expr).together(deep, fraction, **limits)


def collect(
    expr: Any,
    syms: Any,
    func: Callable[[Any], Any] | None = None,
    evaluate: bool | None = None,
    exact: bool | None = False,
    distribute_order_term: bool = True,
    **limits: Any,
) -> Any:
    """Put together all terms that have the same power of something. `Expr.collect` says more.

    >>> from sorrel import collect
    >>> from sorrel.abc import a, b, x
    >>> collect(a*x**2 + b*x**2 + a*x + b, x)
    a*x + b + x**2*(a + b)
    """
    _refuse_evaluate(distribute_order_term)
    return sympify(expr).collect(syms, func, evaluate, exact, **limits)


def _refuse_domains(domains: Mapping[str, Any]) -> None:
    """Refuse other coefficients than fractions, which SymPy asks for by these names."""
    for name, value in domains.items():
        if value:
            raise Unsupported(f"not supported: {name}={value!r}")


def factor(
    f: Any,
    *gens: Any,
    deep: bool = False,
    fraction: bool = True,
    modulus: Any = None,
    gaussian: bool = False,
    extension: Any = None,
    **limits: Any,
) -> Any:
    """Write an expression as a product of polynomials that have no factors of their own.

    `Expr.factor` says more. The coefficients of the factors are fractions.

    >>> from sorrel import factor
    >>> from sorrel.abc import x, y
    >>> factor(x**4 + 4), factor(x**2 - y**2), factor(1/x + 1/y)
    ((x**2 - 2*x + 2)*(x**2 + 2*x + 2), (x - y)*(x + y), (x + y)/(x*y))
    """
    _refuse_domains({"modulus": modulus, "gaussian": gaussian, "extension": extension})
    return sympify(f).factor(*gens, deep=deep, fraction=fraction, **limits)


def sqf(f: Any, *gens: Any, **limits: Any) -> Any:
    """Write an expression as a product of powers of parts that have no square factor.

    >>> from sorrel import sqf
    >>> from sorrel.abc import x
    >>> sqf(2*x**5 + 16*x**4 + 50*x**3 + 76*x**2 + 56*x + 16)
    2*(x + 1)**2*(x + 2)**3
    """
    return sympify(f).factor(*gens, square_free=True, **limits)


def _list(f: Any, gens: tuple[Any, ...], frac: bool, is_sqf: bool, limits: dict[str, Any]) -> Any:
    """Give the number in front and the factors, and with `frac` those below the line as well."""
    (above, factors), (below, factors_below) = factor_lists(f, gens, is_sqf, **limits)
    if factors_below and not frac:
        raise ValueError(f"a polynomial expected, got {f}")

    def written(factors: list[Any]) -> list[tuple[Any, Any]]:
        return [(polynomial_expression(g, own, len(own)), e) for own, g, e in factors]

    unit = above / below
    return (unit, written(factors), written(factors_below)) if frac else (unit, written(factors))


def factor_list(f: Any, *gens: Any, frac: bool = False, **limits: Any) -> Any:
    """Give the number in front, and a list of factors with their exponents.

    With `frac=True` there is another list, of the factors below the fraction line.

    >>> from sorrel import factor_list
    >>> from sorrel.abc import x, y
    >>> factor_list(2*x**3 - 2*x*y**2)
    (2, [(x, 1), (x - y, 1), (x + y, 1)])
    >>> factor_list(x/(2*x + 2), frac=True)
    (QQ(1, 2), [(x, 1)], [(x + 1, 1)])
    """
    return _list(sympify(f), gens, frac, False, limits)


def sqf_list(f: Any, *gens: Any, frac: bool = False, **limits: Any) -> Any:
    """Give the number in front, and a list of parts without square factors with their exponents.

    >>> from sorrel import sqf_list
    >>> from sorrel.abc import x
    >>> sqf_list(2*x**5 + 16*x**4 + 50*x**3 + 76*x**2 + 56*x + 16)
    (2, [(x + 1, 2), (x + 2, 3)])
    """
    return _list(sympify(f), gens, frac, True, limits)


def cancel(f: Any, *gens: Any, **limits: Any) -> Any:
    """Write an expression as one quotient in lowest terms, multiplied out above and below.

    For a pair it gives 1 and the pair without common factors, as SymPy does.

    >>> from sorrel import cancel
    >>> from sorrel.abc import x
    >>> cancel((2*x**2 - 2)/(x**2 - 2*x + 1)), cancel((x**2 - 1, x**2 + x), x)
    ((2*x + 2)/(x - 1), (1, x - 1, x))
    """
    if not isinstance(f, (tuple, list)):
        return sympify(f).cancel(*gens, **limits)
    above, below = map(sympify, f)
    if gens:
        above, below = in_lowest_terms(above, below, gens, **limits)
    return Integer(1), above, below


def ordered(expressions: Iterable[Any]) -> list[Any]:
    """Put expressions into the order in which they are printed.

    >>> from sorrel import ordered
    >>> from sorrel.abc import x, y
    >>> ordered([y, x**2, 3, x])
    [3, x, x**2, y]
    """
    from sorrel._native import in_order

    return list(in_order(list(expressions)))
