"""Runs the examples of a docstring with Sorrel in the place of SymPy."""

import ast
import builtins
import contextlib
import doctest
import io
import re
import signal
import sys
from collections.abc import Iterator
from typing import Any, NamedTuple

import sorrel

FLAGS = doctest.ELLIPSIS | doctest.NORMALIZE_WHITESPACE
# No example needs this many seconds, unless it never ends.
LONGEST = 20
PASSES, NEEDS, FAILS = "passes", "needs", "fails"


class Outcome(NamedTuple):
    """What became of one example. The reason says what it needs, or what is wrong."""

    kind: str
    reason: str = ""


class Imports(ast.NodeTransformer):
    """Takes from sorrel what comes from sympy, and changes nothing else."""

    def visit_ImportFrom(self, node: ast.ImportFrom) -> ast.ImportFrom:
        """Change `from sympy.ntheory import factorint` to `from sorrel import factorint`."""
        if (node.module or "").split(".")[0] == "sympy":
            node.module = "sorrel.abc" if node.module == "sympy.abc" else "sorrel"
        return node

    def visit_Import(self, node: ast.Import) -> ast.Import:
        """Change `import sympy` to `import sorrel as sympy`."""
        for name in node.names:
            if name.name == "sympy":
                name.name, name.asname = "sorrel", name.asname or "sympy"
        return node


def shown(value: object) -> str:
    """How SymPy shows a value.

    Sorrel shows one half as QQ(1, 2), which can be pasted back, and prints it as 1/2. SymPy always
    writes 1/2, so that numbers and expressions are printed here, in lists as well.
    """
    if isinstance(value, dict):
        return "{" + ", ".join(f"{shown(k)}: {shown(v)}" for k, v in value.items()) + "}"
    if isinstance(value, (list, tuple, set)) and value:
        parts = [shown(x) for x in value]
        # SymPy prints a set in order, whatever order Python has.
        inside = ", ".join(sorted(parts) if isinstance(value, set) else parts)
        if isinstance(value, tuple):
            return f"({inside},)" if len(value) == 1 else f"({inside})"
        return f"[{inside}]" if isinstance(value, list) else "{" + inside + "}"
    return str(value) if type(value).__module__.startswith("sorrel") else repr(value)


def display(value: object) -> None:
    """Take the place of sys.displayhook."""
    if value is not None:
        builtins._ = value  # ty: ignore[missing-attribute]
        print(shown(value))


def tidy(text: str) -> str:
    """Without what can't be the same.

    That is the module in the name of a class, and the line breaks in a matrix, which SymPy writes
    row by row.
    """
    text = re.sub(r"<class '[\w.]*?(\w+)'>", r"<class '\1'>", text)
    return re.sub(r"(?<=[\[(])\s+|\s+(?=[\])])", "", text)


def too_long(*_: object) -> None:
    """Stop an example that never ends."""
    raise TimeoutError(f"not done after {LONGEST} seconds")


def run(source: str, names: dict[str, Any]) -> str:
    """Run one example, and give what it prints."""
    tree = Imports().visit(ast.parse(source, mode="single"))
    printed, before = io.StringIO(), sys.displayhook
    signal.signal(signal.SIGALRM, too_long)
    signal.alarm(LONGEST)
    sys.displayhook = display
    try:
        with contextlib.redirect_stdout(printed):
            exec(compile(tree, "<example>", "single"), names)
    finally:
        signal.alarm(0)
        sys.displayhook = before
    return printed.getvalue()


def judge(example: doctest.Example, names: dict[str, Any], is_broken: bool) -> Outcome:
    """Run one example. After a line that was refused, unknown names are no surprise."""
    if doctest.SKIP in example.options:
        return Outcome(NEEDS, "SymPy doesn't run this example either")
    try:
        got = run(example.source, names)
    except sorrel.Unsupported as error:
        return Outcome(NEEDS, str(error))
    except Exception as error:
        kind = type(error).__name__
        if example.exc_msg and example.exc_msg.split(":")[0].split(".")[-1].strip() == kind:
            return Outcome(PASSES)
        if isinstance(error, (TypeError, ValueError)) and "is a rounded number" in str(error):
            return Outcome(NEEDS, "rounded numbers next to exact ones, which Sorrel refuses")
        if is_broken and isinstance(error, NameError):
            return Outcome(NEEDS, "a line above that was refused")
        return Outcome(FAILS, f"{kind}: {error}")
    if doctest.OutputChecker().check_output(tidy(example.want), tidy(got), FLAGS):
        return Outcome(PASSES)
    return Outcome(FAILS, f"it printed {got.strip() or 'nothing'!r}")


def outcomes(test: doctest.DocTest) -> Iterator[tuple[doctest.Example, Outcome]]:
    """Run the examples of one docstring, one after the other."""
    names: dict[str, Any] = {}
    is_broken = False
    for example in test.examples:
        outcome = judge(example, names, is_broken)
        is_broken |= outcome.kind == NEEDS
        yield example, outcome
