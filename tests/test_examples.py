"""Runs the examples in the documentation of the package and in the README."""

import doctest
import inspect
from pathlib import Path

import pytest
import sorrel
from sorrel import _native

README = Path(__file__).resolve().parent.parent / "README.md"


def documented():
    """Everything with a docstring that somebody can call or ask for, by its name."""
    found = {}
    for name in sorrel.__all__:
        thing = getattr(sorrel, name)
        found[name] = thing
        if inspect.isclass(thing):
            own = {f"{name}.{k}": v for k, v in vars(thing).items() if not k.startswith("_")}
            found |= own
    return found


def run(text, name):
    """Runs the examples in a text and gives the number of them."""
    examples = doctest.DocTestParser().get_doctest(text, {}, name, None, 0)
    result = doctest.DocTestRunner(optionflags=doctest.FAIL_FAST).run(examples)
    assert result.failed == 0
    return result.attempted


@pytest.mark.parametrize("name", documented())
def test_docstrings(name):
    run(inspect.getdoc(documented()[name]) or "", name)


def test_everything_that_can_be_called_has_an_example():
    without = [
        name
        for name, thing in documented().items()
        if callable(thing)
        and not isinstance(thing, _native.Ring)
        and ">>>" not in (thing.__doc__ or "")
    ]
    assert without == ["LimitReached", "Unsupported"]


def test_readme():
    assert run(README.read_text(), "README.md") > 0
