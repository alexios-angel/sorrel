"""Runs programs on Windows, from Linux inside of it (WSL). `platforms` uses this."""

import re
import shutil
import subprocess
import time
from collections.abc import Generator
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FOLDER = "sorrel-platforms"
# Nothing is emulated here, so this many seconds are plenty for one kind of tests.
PATIENCE = 600
# Python and the packages for the tests go into the same folder, so that nothing else is changed.
SCRIPT = r"""@echo off
cd /d "%~dp0"
set TEMP=%CD%
set TMP=%CD%
set UV_CACHE_DIR=%CD%\uv-cache
set UV_PYTHON_INSTALL_DIR=%CD%\uv-python
set PYTHONUTF8=1
set CODE=0
"""


def is_here() -> bool:
    """Whether there is a Windows around this Linux."""
    return shutil.which("cmd.exe") is not None


def cmd(arguments: list[str], folder: Path | str = "/mnt/c", timeout: int = 60) -> tuple[str, int]:
    """Run a command of Windows. Gives what it printed, and its exit code."""
    text, code = "", 1
    # When Windows is busy, WSL sometimes can't start a program there. It says so then, and nothing
    # has run.
    for _ in range(20):
        done = subprocess.run(
            ["cmd.exe", "/c", *arguments],
            cwd=folder,
            timeout=timeout,
            check=False,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        text, code = done.stdout.decode(errors="replace").replace("\r\n", "\n"), done.returncode
        if "UtilAcceptVsock" not in text:
            break
        time.sleep(1)
    return text, code


@contextmanager
def folder() -> Generator[Path]:
    """Make a new folder below the one for temporary files of Windows, and delete it at the end."""
    temp = cmd(["echo %TEMP%"])[0].strip()
    place = subprocess.run(["wslpath", "-u", temp], check=True, stdout=subprocess.PIPE, text=True)
    new = Path(place.stdout.strip()) / FOLDER
    # If it is there already, somebody else uses it, and this stops.
    new.mkdir()
    try:
        yield new
    finally:
        stop_programs(new)
        shutil.rmtree(new)


def stop_programs(folder: Path) -> None:
    """End what still runs from this folder because it took too long. It can't be deleted before."""
    place = subprocess.run(["wslpath", "-w", folder], check=True, stdout=subprocess.PIPE, text=True)
    ours = f"Get-Process | Where-Object Path -like '{place.stdout.strip()}\\*'"
    cmd(["powershell", "-NoProfile", "-Command", f"{ours} | Stop-Process -Force"])


def path_in_container(folder: Path) -> str:
    r"""The path C:\a\b as /a/b. Programs of Windows find it there too, on the drive they run from.

    Some tests have the path of the target folder built in, so it has to be the same in both.
    """
    return "/" + "/".join(folder.parts[3:])


def has_uv() -> bool:
    """Whether Windows has uv, which brings Python and the packages for the tests."""
    return cmd(["where uv"])[1] == 0


def test_rust(folder: Path) -> tuple[str, int]:
    """Run all test programs. Gives what they printed, and an exit code."""
    programs = [*folder.glob("*/debug/deps/*.exe"), *folder.glob("examples-*.exe")]
    names = [str(path.relative_to(folder)).replace("/", "\\") for path in sorted(programs)]
    commands = [f'"{name}" --show-output' for name in names]
    return run_all(folder, "rust.cmd", commands)


def test_python(folder: Path) -> tuple[str, int]:
    """Install the wheel, and run the Python tests with both builds in it."""
    copy_repository(folder)
    [wheel] = folder.glob("*.whl")
    # Which crates may use which others is no question for Windows, and it would need Cargo there.
    # With -v the log names a test before it runs, also one that never ends.
    pytest = ("uv run -q --isolated --no-project --python 3.13 --with numpy --with pytest "
              rf"--with {wheel.name} pytest -v --rootdir=repository repository\tests "
              r"--ignore=repository\tests\test_crates.py")  # fmt: skip
    commands = [f"set SORREL_BUILD={build}&& {pytest}" for build in ("x86-64", "x86-64-v3")]
    return run_all(folder, "python.cmd", commands)


def run_all(folder: Path, name: str, commands: list[str]) -> tuple[str, int]:
    """Run these commands one after the other, all of them even if one fails."""
    lines = "".join(f"echo Running {x.replace('&', '^&')}\n{x} || set CODE=1\n" for x in commands)
    (folder / name).write_text(f"{SCRIPT}{lines}exit /b %CODE%\n", newline="\r\n")
    try:
        return cmd([name], folder, PATIENCE)
    except subprocess.TimeoutExpired as error:
        # Windows goes on with the next line when this program ends, but only if the file is there.
        (folder / name).unlink()
        text = (error.stdout or b"").decode(errors="replace").replace("\r\n", "\n")
        last = re.findall("^Running (.+)$", text, re.MULTILINE)[-1:]
        return "\n".join([text, *(f"too slow: {command}" for command in last), ""]), 124


def copy_repository(folder: Path) -> None:
    """Copy the files that git knows, for the Python tests."""
    names = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, check=True, stdout=subprocess.PIPE)
    for name in names.stdout.decode().split("\0"):
        source, target = ROOT / name, folder / "repository" / name
        if name and source.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
