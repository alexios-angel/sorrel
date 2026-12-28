"""Tests how `platforms` reads what other tests print. Its table is only as honest as this."""

import runpy
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
read_tests = runpy.run_path(str(ROOT / "platforms"))["read_tests"]

RUST = """
test products ... {0}
test sums ... ok
skipped, there is no GPU
test result: {0}. 9 passed; 0 failed; 0 ignored
test result: ok. 3 passed; 0 failed; 0 ignored
"""
SLOW = """
error: test failed, to rerun pass `-p sorrel-expr --test limits`

Caused by:
  process didn't exit successfully: `timeout 1200 qemu-s390x limits-0` (exit status: 124)
"""
PYTHON = """
FAILED tests/test_rings.py::test_names - AssertionError
1 failed, 472 passed, 4 skipped in 9.00s
"""


@pytest.mark.parametrize(
    ("text", "code", "tested", "faults"),
    [
        (RUST.format("ok"), 0, "11 tests (1 skipped)", []),
        (RUST.format("FAILED"), 101, "11 tests (1 skipped)", ["products"]),
        (SLOW, 101, "0 tests", ["too slow: -p sorrel-expr --test limits"]),
        (PYTHON, 1, "472 tests (4 skipped)", ["tests/test_rings.py::test_names"]),
        ("3 passed", 139, "3 tests", ["it failed before or after the tests"]),
        ("", 0, "0 tests", ["it failed before or after the tests"]),
    ],
)
def test_what_goes_into_the_table(text, code, tested, faults):
    counted, wrong = read_tests("", text, code)
    assert counted.split() == tested.split()
    assert [fault.split(", see ")[0] for fault in wrong] == faults
