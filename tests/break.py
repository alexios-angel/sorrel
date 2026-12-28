#!/usr/bin/env -S uv run
"""Makes mistakes in the code on purpose, one at a time, and shows whether a test notices.

The mistakes are in breaks.toml. Each is made in a copy of the repository in target/broken, and
mended again before the next one. The idea and most of this script come from Ferrule, by the same
author.
"""

import argparse
import filecmp
import os
import shutil
import signal
import subprocess
import sys
import tomllib
from collections.abc import Callable, Iterator
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from queue import SimpleQueue
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
BROKEN = ROOT / "target/broken"
COPIED = (
    *("Cargo.toml", "Cargo.lock", "pyproject.toml", "uv.lock", ".python-version", "rustfmt.toml"),
    *("README.md", "NOTICE", "COPYING", "COPYING.LESSER"),
    *("crates", "kernels", "python", "tests", "tools"),
)
# A mistake can make a test run for ever.
MINUTES = 10


def files(folder: Path) -> set[Path]:
    """Every file that matters, relative to the folder."""
    found = set()
    for name in COPIED:
        path = folder / name
        found |= set(path.rglob("*")) if path.is_dir() else {path}
    return {
        path.relative_to(folder)
        for path in found
        if path.is_file() and path.suffix != ".so" and "__pycache__" not in path.parts
    }


def copy_to(tree: Path) -> None:
    """Bring a copy up to date. What is the same keeps its date, so that cargo builds little."""
    wanted = files(ROOT)
    for name in files(tree) - wanted:
        (tree / name).unlink()
    for name in wanted:
        source, copy = ROOT / name, tree / name
        if not copy.exists() or not filecmp.cmp(source, copy, shallow=False):
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, copy)
            shutil.copymode(source, copy)


class Copy:
    """One copy of the repository, with a folder of its own for what is built."""

    def __init__(self, tree: Path) -> None:
        """Bring it up to date."""
        self.tree = tree
        copy_to(tree)

    def passes(self, command: list[str], **more: str) -> bool:
        """Run a command in the copy, and say whether it succeeds."""
        env = os.environ | {
            "CARGO_TARGET_DIR": str(self.tree / "target"),
            # The copies work side by side, so each one gets by with one compiler.
            "CARGO_BUILD_JOBS": "1",
            **more,
        }
        env.pop("VIRTUAL_ENV", None)
        quiet = subprocess.DEVNULL
        # In a group of its own, because stopping only cargo or uv leaves the test that it started.
        with subprocess.Popen(command, cwd=self.tree, env=env, stdout=quiet, stderr=quiet,
                              start_new_session=True) as run:  # fmt: skip
            try:
                return run.wait(timeout=60 * MINUTES) == 0
            except subprocess.TimeoutExpired:
                os.killpg(run.pid, signal.SIGKILL)
                return False

    def builds(self, test: str) -> bool:
        """Say whether the code still compiles."""
        if test.startswith("pytest"):
            # `uv run` builds the package again when a file has changed.
            return self.passes(
                ["uv", "run", "--locked", "--quiet", "python", "-c", "import sorrel"]
            )
        return self.cargo_test(test.split(" -- ")[0], "--no-run")

    def succeeds(self, test: str) -> bool:
        """Run some tests."""
        first, *rest = test.split()
        if first == "pytest":
            return self.passes(["uv", "run", "--locked", "--quiet", "pytest", "--exitfirst", *rest])
        return self.cargo_test(test)

    def cargo_test(self, test: str, *options: str) -> bool:
        """Run `cargo test`, with code for processors with AVX2 if that is the first word."""
        more = {"RUSTFLAGS": "-C target-cpu=x86-64-v3"} if test.startswith("avx2 ") else {}
        arguments = test.removeprefix("avx2 ").split()
        return self.passes(["cargo", "test", "--quiet", *options, *arguments], **more)

    def write(self, name: str, text: str) -> bool:
        """Change a file. A kernel is turned into Rust and OpenCL C again."""
        (self.tree / name).write_text(text)
        tool = ["uv", "run", "--isolated", "--locked", "--only-dev", "--quiet", "python",
                "tools/kernels.py"]  # fmt: skip
        return not name.startswith("kernels/") or self.passes(tool)

    def try_mistake(self, mistake: dict[str, str]) -> str:
        """Make one mistake, run its tests and mend it. Gives what is wrong with the tests."""
        text = (self.tree / mistake["file"]).read_text()
        if text.count(mistake["old"]) != 1:
            return f"the old text is there {text.count(mistake['old'])} times"
        broken = text.replace(mistake["old"], mistake["new"])
        try:
            if not self.write(mistake["file"], broken) or not self.builds(mistake["test"]):
                return "it doesn't compile"
            return "NOT NOTICED" if self.succeeds(mistake["test"]) else ""
        finally:
            self.write(mistake["file"], text)


def spread(jobs: int, work: Callable[[Copy, Any], Any], over: list[Any]) -> Iterator[Any]:
    """Do the work for everything in the list, each time in a copy that nobody else is using."""
    copies: SimpleQueue[Copy] = SimpleQueue()
    for number in range(jobs):
        copies.put(Copy(BROKEN / str(number)))

    def with_copy(argument: Any) -> Any:
        copy = copies.get()
        try:
            return work(copy, argument)
        finally:
            copies.put(copy)

    with ThreadPoolExecutor(jobs) as pool:
        yield from pool.map(with_copy, over)


def failing_tests(jobs: int, mistakes: list[dict[str, str]]) -> list[str]:
    """Find tests that fail without any mistake. They would seem to notice everything."""
    tests = sorted({each["test"] for each in mistakes})
    results = zip(tests, spread(jobs, Copy.succeeds, tests), strict=True)
    return [test for test, is_right in results if not is_right]


def report(mistakes: list[dict[str, str]], problems: list[str]) -> int:
    """Say how many mistakes were noticed. Gives 1 if any was not."""
    noticed = problems.count("")
    crates = {each["file"].split("/")[1] for each in mistakes if each["file"].startswith("crates")}
    print(f"\n{noticed} of {len(mistakes)} mistakes in {len(crates)} crates were noticed.")
    return 0 if mistakes and noticed == len(mistakes) else 1


def main() -> int:
    """Run the tests as they are, and then once for each mistake."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", nargs="+", default=[""],
                        help="only mistakes that have one of these texts in them")  # fmt: skip
    parser.add_argument("--jobs", type=int, default=2, help="how many copies to work with")
    options = parser.parse_args()
    listed = tomllib.loads((ROOT / "tests/breaks.toml").read_text())["mistake"]
    mistakes = [
        each
        for each in listed
        if any(text in f"{each['file']} {each['why']}" for text in options.only)
    ]
    if failing := failing_tests(options.jobs, mistakes):
        print("\n".join(f"these fail without a mistake: {test}" for test in failing))
        return 1
    problems = []
    for problem in spread(options.jobs, Copy.try_mistake, mistakes):
        mistake = mistakes[len(problems)]
        print(f"{problem or 'noticed'}: {mistake['file']}: {mistake['why']}", flush=True)
        problems.append(problem)
    return report(mistakes, problems)


if __name__ == "__main__":
    sys.exit(main())
