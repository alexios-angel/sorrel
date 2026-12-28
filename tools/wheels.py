#!/usr/bin/env python3
"""Builds the wheel. On x86-64 it holds two builds, and `import sorrel` takes the best one.

One runs on any x86-64 processor. The other needs AVX2, and is several times as fast for matrices.
Elsewhere there is one build. The wheels go to `dist`, without debugging information.
"""

import argparse
import base64
import hashlib
import os
import platform
import subprocess
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# The compiler's name for processors with AVX2 is also the folder in the wheel, and what
# `best_build` in crates/sorrel-py/src/processor.rs returns.
NEWER = "x86-64-v3"


def build(processor: str | None, folder: Path, options: argparse.Namespace) -> Path:
    """Build a wheel for one processor, without the symbols that nobody needs."""
    command = ["uvx", "maturin@1.17.1", "build", "--locked", "--strip", "-q",
               f"--profile={options.profile}", f"--out={folder}"]  # fmt: skip
    if options.target:
        command.append(f"--target={options.target}")
    if options.target_dir:
        command.append(f"--target-dir={options.target_dir}")
    flags = {"RUSTFLAGS": f"-C target-cpu={processor}"} if processor else {}
    for old in folder.glob("*.whl"):
        old.unlink()
    subprocess.run(command, cwd=ROOT, check=True, env=os.environ | flags)
    [wheel] = folder.glob("*.whl")
    return wheel


def library(wheel: zipfile.ZipFile) -> zipfile.ZipInfo:
    """The compiled half of the package."""
    ends = (".so", ".pyd")
    [found] = [item for item in wheel.infolist() if item.filename.endswith(ends)]
    return found


def join(plain: Path, newer: Path, wheel: Path) -> None:
    """Write a wheel with everything from the first one, and the library from the second one."""
    with zipfile.ZipFile(newer) as second:
        entry = library(second)
        code = second.read(entry)
    entry.filename = entry.filename.replace("/", f"/{NEWER}/")
    # A wheel lists its files with their hashes, and the list comes last.
    digest = base64.urlsafe_b64encode(hashlib.sha256(code).digest()).rstrip(b"=").decode()
    line = f"{entry.filename},sha256={digest},{len(code)}\n".encode()
    with zipfile.ZipFile(plain) as first, zipfile.ZipFile(wheel, "w") as both:
        *others, record = first.infolist()
        for item in others:
            both.writestr(item, first.read(item), zipfile.ZIP_DEFLATED)
        both.writestr(entry, code, zipfile.ZIP_DEFLATED)
        both.writestr(record, line + first.read(record), zipfile.ZIP_DEFLATED)


def main() -> None:
    """Build what this processor or the chosen platform needs, and print the sizes."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", default="release", help="how Cargo builds, such as dev")
    parser.add_argument("--target", help="another platform, by the name that Rust has for it")
    parser.add_argument("--target-dir", type=Path, help="where Cargo works")
    parser.add_argument("--out", type=Path, default=ROOT / "dist")
    options = parser.parse_args()
    options.out = options.out.resolve()
    is_x86 = (options.target or platform.machine().lower()).startswith(("x86_64", "amd64"))
    if not is_x86:
        wheel = build(None, options.out / "single", options)
        final = wheel.replace(options.out / wheel.name)
    else:
        plain = build("x86-64", options.out / "x86-64", options)
        newer = build(NEWER, options.out / NEWER, options)
        final = options.out / plain.name
        join(plain, newer, final)
    print(f"{final}: {final.stat().st_size / 1e6:.1f} MB")
    with zipfile.ZipFile(final) as files:
        sizes = {item.filename: item.file_size for item in files.infolist()}
    for name in sorted(sizes, key=sizes.__getitem__)[-2:]:
        print(f"  {name}: {sizes[name] / 1e6:.1f} MB unpacked")


if __name__ == "__main__":
    main()
