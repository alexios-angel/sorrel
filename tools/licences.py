#!/usr/bin/env python3
"""Writes LICENCES.txt: the licences of all crates whose code ends up in the package.

Their authors ask that these texts come with every copy. `--check` only compares the file.
"""

import argparse
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
HEAD = """The package that is ready to install contains code from the Rust crates below, and from
Rust's standard library, which is under the MIT licence or the Apache License 2.0:
https://github.com/rust-lang/rust
`tools/licences.py` writes this file.
"""


def cargo(*arguments: str) -> str:
    """What a command of Cargo prints."""
    command = ["cargo", *arguments, "--locked"]
    return subprocess.run(command, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout


def licences() -> str:
    """The names, versions and licence texts of the crates that are linked on any platform."""
    tree = cargo("tree", "--package=sorrel-py", "--edges=normal,no-proc-macro", "--target=all",
                 "--prefix=none", "--format={p}")  # fmt: skip
    linked = {tuple(line.split()[:2]) for line in tree.splitlines()}
    parts = [HEAD]
    packages = json.loads(cargo("metadata", "--format-version=1"))["packages"]
    for package in sorted(packages, key=lambda package: (package["name"], package["version"])):
        if not package["source"] or (package["name"], f"v{package['version']}") not in linked:
            continue
        parts.append(f"{'=' * 80}\n{package['name']} {package['version']}: {package['license']}\n")
        folder = Path(package["manifest_path"]).parent
        texts = [path for path in sorted(folder.iterdir()) if is_licence(path)]
        if not texts:
            sys.exit(f"{package['name']} has no file with its licence")
        parts += [path.read_text().strip() + "\n" for path in texts]
    return "\n".join(parts)


def is_licence(path: Path) -> bool:
    """Whether this is a usual name. If there is a choice, MIT is taken and not Apache."""
    name = path.name.upper()
    return name.startswith(("LICENSE", "LICENCE", "COPYING", "COPYRIGHT")) and "APACHE" not in name


def main() -> None:
    """Write the file, or see whether it is up to date."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="change nothing")
    path, text = ROOT / "LICENCES.txt", licences()
    if not parser.parse_args().check:
        path.write_text(text)
    elif not path.exists() or path.read_text() != text:
        sys.exit("LICENCES.txt is out of date. Run tools/licences.py")


if __name__ == "__main__":
    main()
