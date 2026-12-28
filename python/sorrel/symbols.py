"""Many symbols at once.

The notation for ranges, and what comes out of it, is that of `symbols` in SymPy's `core/symbol.py`
(Copyright 2006-2023 SymPy Development Team, BSD licence).
"""

import itertools
import re
import string
from collections.abc import Callable, Iterable
from typing import Any

from sorrel._native import Symbol

_RANGE = re.compile(r"([0-9]*:[0-9]+|[a-zA-Z]?:[a-zA-Z])")
# A comma, a colon or a space that belongs to a name has a backslash in front.
_PART_OF_NAME = {r"\,": "\0", r"\:": "\1", r"\ ": "\2"}


def _in_range(text: str) -> list[str]:
    """What is in `3:7` or `a:d`. The last letter is part of it, but the last number isn't."""
    start, end = text.split(":")
    if end.isdigit():
        return [str(i) for i in range(int(start or 0), int(end))]
    letters = string.ascii_letters
    return list(letters[letters.index(start or "a") : letters.index(end) + 1])


def _with_ranges(name: str) -> list[str]:
    """All names that one with ranges stands for: x0, x1 and x2 for `x:3`."""
    parts = _RANGE.split(name)
    if any(":" in part for part in parts[::2]):
        raise ValueError(f"a range in {name!r} has no end")
    for i in range(1, len(parts), 2):
        # Brackets only keep the range apart from the rest of the name.
        if parts[i - 1].endswith("(") and parts[i + 1].startswith(")"):
            parts[i - 1], parts[i + 1] = parts[i - 1][:-1], parts[i + 1][1:]
    choices = [_in_range(part) if i % 2 else [part] for i, part in enumerate(parts)]
    return ["".join(choice) for choice in itertools.product(*choices)]


def symbols(
    names: str | Iterable[Any],
    *,
    cls: Callable[..., Any] = Symbol,
    seq: bool = False,
    **assumptions: bool | None,
) -> Any:
    """Make one symbol or several.

    The names are separated by spaces or commas. A comma at the end, or a range, gives a tuple.
    `x:3` stands for x0, x1 and x2, and `a:d` for a, b, c and d. What is said about them holds for
    all.

    >>> from sorrel import symbols
    >>> x, y = symbols("x y")
    >>> symbols("x:3"), symbols("a:c, n", integer=True)
    ((x0, x1, x2), (a, b, c, n))
    """
    if not isinstance(names, str):
        each = (symbols(name, cls=cls, seq=seq, **assumptions) for name in names)
        return type(names)(each)  # ty: ignore[too-many-positional-arguments]
    for written, mark in _PART_OF_NAME.items():
        names = names.replace(written, mark)
    listed = names.strip().removesuffix(",").rstrip().split(",")
    if not all(part.strip() for part in listed):
        raise ValueError(f"a name is missing in {names!r}")
    words = [word for part in listed for word in part.split()]
    found = [name for word in words for name in _with_ranges(word)]
    for written, mark in _PART_OF_NAME.items():
        found = [name.replace(mark, written[1]) for name in found]
    made = tuple(cls(name, **assumptions) for name in found)
    is_tuple = seq or names.rstrip().endswith(",") or any(":" in word for word in words)
    return made if is_tuple or len(made) != 1 else made[0]
