"""Times calls from Python, with python-flint or with Sorrel: calls.py flint|sorrel FILE SECONDS.

It prints the same line as the programs do: the best time, the peak memory, and the answer.
"""

import argparse
import importlib
import struct
import timeit
from pathlib import Path
from typing import Any

import numpy as np


class Flint:
    """The same objects in python-flint."""

    def __init__(self) -> None:
        """Load the package."""
        self.flint = importlib.import_module("flint")
        self.integer = self.flint.fmpz
        self.fraction = self.flint.fmpq
        self.polynomial = self.flint.fmpz_poly

    def residue(self, value: int, p: int) -> object:
        """A number modulo p."""
        return self.flint.nmod(value, p)

    def matrix(self, size: int, entries: list[int]) -> object:
        """A square matrix over the integers."""
        return self.flint.fmpz_mat(size, size, entries)

    def ints(self, polynomial: Any) -> list[int]:  # noqa: ANN401
        """The coefficients of a polynomial as plain numbers."""
        return [int(x) for x in polynomial.coeffs()]

    def from_numpy(self, array: np.ndarray, p: int) -> object:
        """A matrix modulo p. python-flint takes a list."""
        return self.flint.nmod_mat(*array.shape, array.ravel().tolist(), p)

    def to_numpy(self, matrix: Any) -> np.ndarray:  # noqa: ANN401
        """The entries of a matrix modulo p."""
        entries = np.array([int(x) for x in matrix.entries()], dtype=np.int64)
        return entries.reshape(matrix.nrows(), matrix.ncols())


class Sorrel:
    """The same objects in Sorrel."""

    def __init__(self) -> None:
        """Load the package."""
        self.sorrel: Any = importlib.import_module("sorrel")
        self.integer = self.sorrel.ZZ
        self.fraction = self.sorrel.QQ
        self.polynomial = self.sorrel.ZZ["x"]

    def residue(self, value: int, p: int) -> object:
        """A number modulo p."""
        return self.sorrel.GF(p)(value)

    def matrix(self, size: int, entries: list[int]) -> object:
        """A square matrix over the integers."""
        rows = [entries[i : i + size] for i in range(0, size * size, size)]
        return self.sorrel.Matrix(self.sorrel.ZZ, rows)

    def ints(self, polynomial: Any) -> list[int]:  # noqa: ANN401
        """The coefficients of a polynomial as plain numbers."""
        return polynomial.to_ints()

    def from_numpy(self, array: np.ndarray, p: int) -> object:
        """A matrix modulo p."""
        return self.sorrel.Matrix(self.sorrel.GF(p), array)

    def to_numpy(self, matrix: Any) -> np.ndarray:  # noqa: ANN401
        """The entries of a matrix modulo p."""
        return np.asarray(matrix)


def read_question(path: Path) -> tuple[str, list[list[int]]]:
    """The operation and its numbers, all of which fit into eight bytes."""
    data = path.read_bytes()
    (count,) = struct.unpack_from("<Q", data, 32)
    arguments, place = [], 40
    for _ in range(count):
        (length, width) = struct.unpack_from("<QQ", data, place)
        numbers = np.frombuffer(data, "<i8", length * width // 8, place + 16)
        arguments.append(numbers.tolist())
        place += 16 + length * width
    return data[:32].rstrip(b"\0").decode(), arguments


def prepare(library: Any, operation: str, given: list[list[int]]) -> tuple[str, dict[str, Any]]:  # noqa: ANN401
    """The statement to time, and the values that it uses."""
    kind, _, action = operation.removeprefix("call_").partition("_")
    if kind == "det":
        return "m.det()", {"m": library.matrix(given[0][0], given[1])}
    if kind == "ints":
        statement = "library.polynomial(numbers)" if action == "in" else "library.ints(f)"
        return statement, {
            "library": library,
            "numbers": given[0],
            "f": library.polynomial(given[0]),
        }
    if kind == "numpy":
        p, size = given[0][0], given[1][0]
        array = np.array(given[2], dtype=np.int64).reshape(size, size)
        statement = "library.from_numpy(array, p)" if action == "in" else "library.to_numpy(m)"
        m = library.from_numpy(array, p)
        return statement, {"library": library, "array": array, "p": p, "m": m}
    a, b = operands(library, kind, given)
    return {"add": "a + b", "mul": "a * b"}[action], {"a": a, "b": b}


def operands(library: Any, kind: str, given: list[list[int]]) -> tuple[object, object]:  # noqa: ANN401
    """Two values of one kind."""
    if kind == "int":
        return library.integer(given[0][0]), library.integer(given[1][0])
    if kind == "fraction":
        (n, d, m, e) = (x[0] for x in given)
        return library.fraction(n, d), library.fraction(m, e)
    if kind == "mod":
        p = given[0][0]
        return library.residue(given[1][0], p), library.residue(given[2][0], p)
    return library.polynomial(given[0]), library.polynomial(given[1])


def answer(library: Any, operation: str, value: Any) -> str:  # noqa: ANN401
    """The value as text that doesn't depend on the library."""
    if operation in ("call_ints_in", "call_poly_mul"):
        value = library.ints(value)
    elif operation == "call_numpy_in":
        value = library.to_numpy(value)
    if isinstance(value, np.ndarray):
        value = value.tolist()
    text = str(value).replace(" ", "")
    return text if len(text) < 60 else str(hash_of(text))


def hash_of(text: str) -> int:
    """A short number for a long text."""
    return int.from_bytes(importlib.import_module("hashlib").sha256(text.encode()).digest()[:8])


def peak_memory() -> int:
    """The most memory that this process has used since it was told to forget the peak, in KiB."""
    status = Path("/proc/self/status").read_text()
    return int(status.split("VmHWM:")[1].split()[0])


def best_time(timer: timeit.Timer, seconds: float) -> float:
    """Repeat the call until the time is used up. Short calls are timed in groups."""
    group, best, spent = 1, float("inf"), 0.0
    while spent < seconds or best == float("inf"):
        taken = timer.timeit(group)
        spent += taken
        if taken < 1e-3:
            group *= 2
        else:
            best = min(best, taken / group)
    return best


def main() -> None:
    """Read the question, time the call, and print the line."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", choices=["flint", "sorrel"])
    parser.add_argument("file", type=Path)
    parser.add_argument("seconds", type=float)
    options = parser.parse_args()
    library = Flint() if options.library == "flint" else Sorrel()
    operation, given = read_question(options.file)
    statement, values = prepare(library, operation, given)
    timer = timeit.Timer(statement, globals=values)
    Path("/proc/self/clear_refs").write_text("5")
    best = best_time(timer, options.seconds)
    memory = peak_memory()
    print(f"{best:.9e} {memory} {answer(library, operation, eval(statement, values))}")


if __name__ == "__main__":
    main()
