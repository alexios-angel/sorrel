"""All letters as symbols: `from sorrel.abc import x, y`.

The Greek ones have their names, such as `alpha`.
"""

import string
from typing import Any

from sorrel._native import Symbol

# "lambda" means something else in Python, so that the name is `lamda`, as in SymPy.
_GREEK = """alpha beta gamma delta epsilon zeta eta theta iota kappa lamda mu nu xi omicron pi rho
    sigma tau upsilon phi chi psi omega"""
_all: dict[str, Any] = {name: Symbol(name) for name in [*string.ascii_letters, *_GREEK.split()]}
globals().update(_all)
# The names that mean something else in SymPy. They can be given to `sympify` as `locals`.
_clash1 = {name: _all[name] for name in "EINOQS"}
_clash2 = {name: _all[name] for name in ["beta", "gamma", "pi", "zeta"]}
_clash = _clash1 | _clash2


def __getattr__(name: str) -> Any:
    """Tell type checkers that there are more names than they can see."""
    raise AttributeError(f"sorrel.abc has no {name!r}")
