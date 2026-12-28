"""Tests the choice between two builds, and the script that puts both into one wheel."""

import os
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

import pytest
import sorrel
from sorrel import _native

ROOT = Path(__file__).resolve().parent.parent
sys.path.append(str(ROOT / "tools"))

import wheels  # noqa: E402


def which(folder, **more):
    """Imports the package that is in this folder, and says from where it took the library."""
    program = "from sorrel import *; import sorrel; print(sorrel._native.__file__, ZZ(2) ** 70)"
    env = {name: value for name, value in os.environ.items() if name != "SORREL_BUILD"}
    done = subprocess.run([sys.executable, "-c", program], cwd=folder, env=env | more,
                          check=True, capture_output=True, text=True)  # fmt: skip
    path, number = done.stdout.rsplit(maxsplit=1)
    assert int(number) == 2**70
    return Path(path).relative_to(folder.resolve() / "sorrel").parent.as_posix()


def test_the_build_that_was_asked_for_runs():
    expected = os.environ.get("SORREL_BUILD", sorrel.build())
    assert sorrel.build() == expected
    assert _native.best_build() in {expected, "x86-64-v3"}


@pytest.mark.skipif(_native.best_build() != wheels.NEWER, reason="it needs a processor with AVX2")
def test_the_best_build_is_taken_if_it_is_there(tmp_path):
    package, library = tmp_path / "sorrel", Path(_native.__file__)
    ignored = shutil.ignore_patterns("_native.*[!i]", "x86-64*", "__pycache__")
    shutil.copytree(Path(sorrel.__file__).parent, package, ignore=ignored)
    shutil.copy(library, package)
    assert which(tmp_path) == "."
    (package / wheels.NEWER).mkdir()
    shutil.copy(library, package / wheels.NEWER)
    assert which(tmp_path) == wheels.NEWER
    assert which(tmp_path, SORREL_BUILD="x86-64") == "."


def test_a_wheel_with_two_builds(tmp_path):
    plain, newer, both = (tmp_path / name for name in ("plain", "newer", "both"))
    for path, code in ((plain, "old"), (newer, "new")):
        with zipfile.ZipFile(path, "w") as wheel:
            wheel.writestr("sorrel/_native.abi3.so", code)
            wheel.writestr("sorrel/_native.pyi", "")
            wheel.writestr("sorrel-1.dist-info/RECORD", "sorrel/_native.abi3.so,sha256=x,3\n")
    wheels.join(plain, newer, both)
    with zipfile.ZipFile(both) as wheel:
        assert wheel.read("sorrel/_native.abi3.so") == b"old"
        assert wheel.read("sorrel/x86-64-v3/_native.abi3.so") == b"new"
        assert wheel.namelist()[-1] == "sorrel-1.dist-info/RECORD"
        record = wheel.read("sorrel-1.dist-info/RECORD").decode()
    # printf new | openssl dgst -sha256 -binary | basenc --base64url
    digest = "EVB6Di9eadXfpApiob17buV-a82FxnybhDGzb_8hxDc"
    assert f"sorrel/x86-64-v3/_native.abi3.so,sha256={digest},3" in record.splitlines()
    assert record.count("\n") == 2
