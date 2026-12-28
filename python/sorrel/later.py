"""Names from SymPy for which Sorrel has nothing yet.

They can be imported, so that a program gets as far as it can. Whoever uses one is told what is
missing.
"""

from sorrel._native import Unsupported

_WHAT_IS_MISSING = {
    "trigonometric functions": """sin cos tan cot sec csc asin acos atan acot asec acsc atan2 sinh
        cosh tanh coth sech csch asinh acosh atanh sinc trigsimp expand_trig""",
    "logarithms": "log ln expand_log logcombine LambertW",
    "special functions": """gamma loggamma digamma polygamma beta erf erfc zeta besselj bessely
        legendre chebyshevt chebyshevu hermite laguerre expand_func""",
    "rounding and the parts of complex numbers": """floor ceiling frac sign re im arg conjugate
        Max Min Piecewise Heaviside DiracDelta""",
    "derivatives and integrals as expressions": "Derivative Integral integrate Subs",
    "sums and products as expressions": "Sum Product summation product",
    "infinity and limits": "oo zoo nan limit Limit series Order O residue",
    "patterns": "Wild WildFunction",
    "symbols that are never the same": "Dummy Lambda",
    "algebraic numbers": """AlgebraicNumber CRootOf RootOf RootSum rootof minimal_polynomial
        minpoly primitive_element""",
    "rounded numbers": "Float RealNumber RR CC equal_valued",
    "solving equations": """Eq Ne Lt Le Gt Ge solve solveset linsolve nonlinsolve roots dsolve
        rsolve diophantine groebner reduce_inequalities""",
    "sets and logic": """Interval FiniteSet Union Intersection And Or Not Xor Contains
        Reals Integers Naturals""",
    "simplifying": """simplify radsimp powsimp powdenest ratsimp combsimp gammasimp hyperexpand
        besselsimp cse nsimplify kernS""",
    "SymPy's own classes for the parts of expressions": """Basic Tuple Number NumberSymbol
        AppliedUndef DMP Mod""",
    "SymPy's parsers and printers": """parse_expr pprint pretty latex mathml srepr lambdify
        ccode pycode fcode""",
    "matrices that store only what isn't zero": "SparseMatrix ImmutableMatrix MatrixSymbol",
    "a table of primes that every part of a program changes": "sieve",
}
NEEDS = {name: what for what, names in _WHAT_IS_MISSING.items() for name in names.split()}


class Later:
    """A name that stands for something missing. Every use is refused, except passing it on."""

    def __init__(self, name: str) -> None:
        """Take the name, which has to be in the table."""
        self._name = name

    def _refuse(self, *_: object, **__: object) -> None:
        raise Unsupported(f"not supported: {self._name}, which needs {NEEDS[self._name]}")

    def __getattr__(self, name: str) -> None:
        """Refuse everything but the questions that Python asks by itself."""
        if name.startswith("__"):
            raise AttributeError(name)
        self._refuse()

    def __repr__(self) -> str:
        """Give the name."""
        return self._name


_USES = """call getitem iter bool float abs neg add sub mul truediv pow radd rsub rmul rtruediv rpow
    lt le gt ge"""
for _use in _USES.split():
    setattr(Later, f"__{_use}__", Later._refuse)
