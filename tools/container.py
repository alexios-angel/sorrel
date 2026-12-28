"""What `bench` and `compare` share: Sorrel built twice, and the container that has the judges."""

import json
import os
import subprocess
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / "target"
# `best` is everything that this processor can do, and `small` runs on any x86-64 processor.
MARCH = {"best": "x86-64-v3", "small": "x86-64"}


def run(command: list[str], **more: str) -> None:
    """Run a command, and stop when it fails."""
    subprocess.run(command, cwd=ROOT, check=True, env=os.environ | more)


def folder(setting: str) -> Path:
    """Where the build for this setting is."""
    return TARGET / f"bench-{setting}"


def build_program(setting: str) -> None:
    """Build the program that runs the benchmarks."""
    run(["cargo", "build", "--locked", "--release", "-q", "-p", "sorrel-bench",
         "--target-dir", str(folder(setting))],
        RUSTFLAGS=f"-C target-cpu={MARCH[setting]}")  # fmt: skip


def build_package(setting: str, profile: str = "release") -> None:
    """Build the Python package, and unpack it."""
    wheels = folder(setting) / "wheels"
    run(["uvx", "-q", "maturin", "build", "--locked", f"--profile={profile}", "-q",
         "--target-dir", str(folder(setting)), "--out", str(wheels)],
        RUSTFLAGS=f"-C target-cpu={MARCH[setting]}")  # fmt: skip
    newest = max(wheels.glob("*.whl"), key=lambda path: path.stat().st_mtime)
    run(["uv", "pip", "install", "-q", "--no-deps", "--reinstall",
         "--target", str(folder(setting) / "python"), str(newest)])  # fmt: skip


def ask(memory: str, folders: dict[Path, str], command: list[str]) -> Iterator[dict[str, Any]]:
    """Run a command in the container, without a network, and read the lines of JSON it prints."""
    if subprocess.run(["podman", "image", "exists", "sorrel-judges"], check=False).returncode:
        run([str(ROOT / "benchmarks/judges/build")])
    for source in folders:
        source.mkdir(parents=True, exist_ok=True)
    podman = ["podman", "run", "--rm", "--network=none", f"--memory={memory}",
              f"--memory-swap={memory}", "--env=PYTHONPATH=/sorrel/python",
              *(f"--volume={source}:{place}:ro" for source, place in folders.items()),
              "sorrel-judges", *command]  # fmt: skip
    # podman leaves an empty file behind where it runs when the memory was not enough.
    process = subprocess.Popen(podman, cwd=TARGET, stdout=subprocess.PIPE, text=True)
    assert process.stdout
    for line in process.stdout:
        yield json.loads(line)
    if process.wait():
        sys.exit("the container failed")
