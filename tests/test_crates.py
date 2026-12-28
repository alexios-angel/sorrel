"""The rules for crates: which ones may know each other, no C, and no unsafe code.

The checks for C and the table of crates come from Zorn (Alexios Angel, 2026, Apache-2.0 WITH
LLVM-exception).
"""

import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Which other crates of Sorrel each one may use directly. A new arrow has to be added here.
USES = {
    "sorrel-base": "",
    "sorrel-word": "base",
    "sorrel-int": "base word",
    "sorrel-ring": "base word int",
    "sorrel-poly": "base int ring",
    "sorrel-finite": "base int ring poly",
    "sorrel-matrix": "base int ring poly finite",
    "sorrel-lattice": "base int ring matrix",
    "sorrel-factor": "base int ring poly finite matrix lattice",
    "sorrel-opencl": "base int ring matrix",
    "sorrel-mpoly": "base word int ring poly finite matrix factor",
    "sorrel-expr": "base int ring mpoly",
    "sorrel-prime": "base word int",
    "sorrel-py": "opencl base int ring poly finite matrix expr factor mpoly prime",
    "sorrel-bench": "opencl base word int ring poly finite matrix expr lattice factor mpoly prime",
}

# Files that may contain unsafe code, and why there is no other way.
UNSAFE: dict[str, str] = {
    "crates/sorrel-opencl/src/driver.rs": "it calls the driver of the GPU, which is a C library",
}

# Crates that run a program while they are built, and what it does. It has to be read before
# a crate is added here.
BUILD_SCRIPTS = {
    # These come with the macros of logos.
    "proc-macro2": "tries out whether the compiler takes some lines of Rust",
    "quote": "asks the compiler for its version",
    "serde": "writes a module, and asks the compiler for its version",
    "serde_core": "writes a module, and asks the compiler for its version",
}
C_BUILDERS = {"autotools", "bindgen", "cc", "cmake", "cxx-build", "nasm-rs", "pkg-config", "vcpkg"}


def metadata():
    command = ["cargo", "metadata", "--locked", "--format-version", "1"]
    return json.loads(subprocess.run(command, cwd=ROOT, check=True, stdout=subprocess.PIPE).stdout)


def users_of_c(data):
    """The crates that could bring in C, apart from PyO3 and what it needs."""
    nodes = {node["id"]: node["deps"] for node in data["resolve"]["nodes"]}
    todo = [package["id"] for package in data["packages"] if package["source"] is None]
    found, seen = set(), set()
    while todo:
        crate = todo.pop()
        if crate not in seen:
            seen.add(crate)
            todo += [dep["pkg"] for dep in nodes[crate] if dep["name"] != "pyo3"]
    for package in data["packages"]:
        has_script = any("custom-build" in target["kind"] for target in package["targets"])
        is_unread = has_script and package["name"] not in BUILD_SCRIPTS
        is_c = package["links"] or package["name"] in C_BUILDERS
        if package["id"] in seen and (is_c or is_unread):
            found.add(package["name"])
    return found


def test_nothing_builds_or_links_c():
    assert users_of_c(metadata()) == set()


def test_a_crate_with_c_is_noticed():
    changes = [{"links": "z"}, {"name": "cc"}, {"targets": [{"kind": ["custom-build"]}]}]
    for change in changes:
        data = metadata()
        next(p for p in data["packages"] if p["name"] == "sorrel-base").update(change)
        assert users_of_c(data)


def test_only_the_python_crate_uses_pyo3():
    own = [package for package in metadata()["packages"] if package["source"] is None]
    users = [p["name"] for p in own if any(d["name"] == "pyo3" for d in p["dependencies"])]
    assert users == ["sorrel-py"]


def test_crates_use_only_what_they_may():
    for package in metadata()["packages"]:
        if package["source"] is None:
            uses = {
                dependency["name"].removeprefix("sorrel-")
                for dependency in package["dependencies"]
                if dependency["name"].startswith("sorrel-") and dependency["kind"] != "dev"
            }
            assert uses == set(USES[package["name"]].split()), package["name"]


def test_unsafe_code_is_only_where_it_may_be():
    found = {
        str(path.relative_to(ROOT))
        for path in ROOT.glob("crates/*/src/**/*.rs")
        if re.search(r"^[^/\n]*\bunsafe\b(?!_code)", path.read_text(), re.MULTILINE)
    }
    assert found == set(UNSAFE)


def test_every_crate_forbids_unsafe_code():
    for manifest in ROOT.glob("crates/*/Cargo.toml"):
        name = f"crates/{manifest.parent.name}/"
        if not any(path.startswith(name) for path in UNSAFE):
            assert "[lints]\nworkspace = true" in manifest.read_text(), name


def test_next_to_unsafe_code_every_other_file_forbids_it():
    for crate in {ROOT / path.split("/src/")[0] for path in UNSAFE}:
        files = {str(path.relative_to(ROOT)): path.read_text() for path in crate.rglob("*.rs")}
        without = {name for name, text in files.items() if "\n#![deny(unsafe_code)]\n" not in text}
        assert without == set(UNSAFE) & set(files)


def test_prototypes_stay_among_themselves():
    package = ROOT / "python/sorrel"
    files = [*package.rglob("*.py"), *package.rglob("*.pyi")]
    others = [p for p in files if "prototype" not in p.relative_to(package).parts]
    assert others
    assert not [p for p in others if re.search(r"\bprototype\b", p.read_text())]
