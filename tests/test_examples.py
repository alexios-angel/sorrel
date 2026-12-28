"""Runs the examples in the documentation of the package and in the README."""

import doctest
import inspect
import re
from pathlib import Path

import pytest
import sorrel
from sorrel import _native, prototype

ROOT = Path(__file__).resolve().parent.parent
README = ROOT / "README.md"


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


def blocks():
    """The blocks of code in the README. `cargo test` runs those in Rust."""
    return re.findall(r"^```\S+\n(.*?)^```", README.read_text(), re.MULTILINE | re.DOTALL)


def words(text):
    """A text without its line breaks and its indentation."""
    return " ".join(text.split())


def test_readme_quotes_files_as_they_are():
    quoted = 0
    for block in blocks():
        first, _, rest = block.partition("\n")
        if path := re.fullmatch(r"(?://|#) (\S+/\S+)", first):
            assert words(rest) in words((ROOT / path[1]).read_text()), path[1]
            quoted += 1
    assert quoted == 4


def test_readme_shows_a_test_that_passes():
    shown = [block for block in blocks() if "def test_" in block]
    assert len(shown) == 1
    names = {}
    exec(shown[0], names)
    names["test_gcd_like_the_prototype"]()


def test_there_is_no_prototype_left():
    package = Path(sorrel.__file__).parent / "prototype"
    assert [path.name for path in package.iterdir() if path.suffix == ".py"] == ["__init__.py"]
    assert not [name for name in vars(prototype) if not name.startswith("__")]
