"""The benchmarks: what is asked, and with which numbers.

Sorrel and the judges read the same files, which are made here. Once a benchmark is committed it is
never changed or removed. New ones may be added.
"""

import hashlib
import struct
from array import array
from collections.abc import Callable, Iterable, Sequence
from itertools import product
from math import comb
from typing import NamedTuple

P30 = 2**30 - 35
P62 = 2**62 - 57
P256 = 2**256 - 189
# The largest prime below 2^30 for which x^250 - 2 and x^250 - 3 have no factors.
P30_BINOMIAL = 1073741741
# The first one, x^6 + ..., was meant to have no factors mod P30, but it has three. So those two
# benchmarks compute modulo a polynomial and not in a field. The work is the same, and a benchmark
# never changes. The other two are the usual ones for these fields.
MODULUS_P30_6 = [727395179, 223048987, 835197383, 668337571, 370078048, 610070726, 1]
MODULUS_2_8 = [1, 0, 1, 1, 1, 0, 0, 0, 1]
MODULUS_3_5 = [1, 2, 0, 0, 0, 1]

Argument = Sequence[int] | bytes
Terms = dict[tuple[int, ...], int]


class Random:
    """The same numbers on every machine: SHAKE-128 of the benchmark's name."""

    def __init__(self, name: str) -> None:
        """Start the sequence that belongs to this name."""
        self.name = name
        self.calls = 0

    def bytes(self, count: int) -> bytes:
        """The next bytes."""
        self.calls += 1
        return hashlib.shake_128(f"{self.name} {self.calls}".encode()).digest(count)

    def below(self, count: int, limit: int) -> list[int]:
        """Numbers from 0 to limit - 1."""
        if limit < 2**40:
            return [word % limit for word in array("Q", self.bytes(8 * count))]
        size = limit.bit_length() // 8 + 9
        data = self.bytes(size * count)
        parts = (data[i : i + size] for i in range(0, len(data), size))
        return [int.from_bytes(part, "little") % limit for part in parts]

    def signed(self, count: int, bits: int) -> list[int]:
        """Numbers of up to this many bits, half of them negative."""
        return [-(x >> 1) if x & 1 else x >> 1 for x in self.below(count, 2 ** (bits + 1))]

    def full(self, count: int, bits: int) -> list[int]:
        """Positive numbers of exactly this many bits."""
        return [x + 2 ** (bits - 1) for x in self.below(count, 2 ** (bits - 1))]

    def prime(self, digits: int) -> int:
        """A prime with this many decimal digits, from the upper part, so that products are long."""
        (start,) = self.below(1, 6 * 10 ** (digits - 1))
        number = (4 * 10 ** (digits - 1) + start) | 1
        while not is_probably_prime(number):
            number += 2
        return number


def is_probably_prime(n: int) -> bool:
    """Miller and Rabin's test with 24 bases."""
    if n < 100:
        return n in {p for p in range(2, 100) if all(p % d for d in range(2, p))}
    twos = ((n - 1) & (1 - n)).bit_length() - 1
    for base in range(2, 26):
        x = pow(base, (n - 1) >> twos, n)
        if x not in (1, n - 1) and all((x := x * x % n) != n - 1 for _ in range(twos - 1)):
            return False
    return True


def times(a: Sequence[int], b: Sequence[int]) -> list[int]:
    """The product of two polynomials, given by their coefficients, lowest first."""
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def times_mod(a: Sequence[int], b: Sequence[int], p: int) -> list[int]:
    """The same modulo p, through one product of two large numbers."""
    size = (2 * p.bit_length() + len(a).bit_length()) // 8 + 1

    def packed(coefficients: Sequence[int]) -> int:
        return int.from_bytes(b"".join(x.to_bytes(size, "little") for x in coefficients), "little")

    count = len(a) + len(b) - 1
    data = (packed(a) * packed(b)).to_bytes(count * size, "little")
    parts = (data[i : i + size] for i in range(0, len(data), size))
    return [int.from_bytes(part, "little") % p for part in parts]


def from_roots(roots: Sequence[int], p: int) -> list[int]:
    """The polynomial with these roots modulo p."""
    if len(roots) == 1:
        return [-roots[0] % p, 1]
    half = len(roots) // 2
    return times_mod(from_roots(roots[:half], p), from_roots(roots[half:], p), p)


def shifted_binomial(degree: int, shift: int, constant: int, p: int) -> list[int]:
    """The coefficients of (x + shift)^degree - constant modulo p."""
    result = [comb(degree, k) * pow(shift, degree - k, p) % p for k in range(degree + 1)]
    result[0] = (result[0] - constant) % p
    return result


def swinnerton_dyer(count: int) -> list[int]:
    """The polynomial whose roots are the sums of +-sqrt(p) for the first primes p."""
    f = [0, 1]
    for p in [2, 3, 5, 7, 11, 13][:count]:
        # f(x + s) = even + s * odd for s = sqrt(p), and the next one is f(x + s) * f(x - s).
        parts = [[0] * len(f), [0] * len(f)]
        for k, i in ((n, m) for n in range(len(f)) for m in range(n + 1)):
            parts[(k - i) % 2][i] += f[k] * comb(k, i) * p ** ((k - i) // 2)
        squares = (times(part, part) for part in parts)
        f = [a - p * b for a, b in zip(*squares, strict=True)]
    return f


def times_terms(f: Terms, g: Terms) -> Terms:
    """The product of two polynomials in several variables."""
    result: Terms = {}
    for (e, a), (d, b) in product(f.items(), g.items()):
        key = tuple(map(int.__add__, e, d))
        result[key] = result.get(key, 0) + a * b
    return {key: value for key, value in result.items() if value}


def power_terms(f: Terms, exponent: int) -> Terms:
    """A power of a polynomial in several variables."""
    (first, *_) = f
    result = {(0,) * len(first): 1}
    for _ in range(exponent):
        result = times_terms(result, f)
    return result


def linear(variables: int) -> Terms:
    """One plus the sum of the variables."""
    units = [tuple(int(i == j) for j in range(variables)) for i in range(variables)]
    return dict.fromkeys([(0,) * variables, *units], 1)


def plus_one(f: Terms) -> Terms:
    """The polynomial plus 1."""
    (first, *_) = f
    zero = (0,) * len(first)
    return f | {zero: f.get(zero, 0) + 1}


def random_terms(r: Random, variables: int, count: int, degree: int, bits: int) -> Terms:
    """A polynomial with random exponents up to a degree in each variable, and a constant term."""
    exponents = r.below(count * variables, degree + 1)
    keys = [tuple(exponents[i * variables : (i + 1) * variables]) for i in range(count)]
    coefficients = [2 * c + 1 for c in r.signed(count, bits)]
    return dict(zip([*keys, (0,) * variables], [*coefficients, 1], strict=True))


def flat(f: Terms) -> list[list[int]]:
    """A polynomial as two arguments: all exponents in a row, and the coefficients."""
    items = sorted(f.items(), reverse=True)
    return [[e for key, _ in items for e in key], [c for _, c in items]]


def common(r: Random, degree: int, shared: int, p: int) -> list[list[int]]:
    """Two polynomials mod p of the same degree with a common factor."""
    factor, a, b = ([*r.below(d, p), 1] for d in (shared, degree - shared, degree - shared))
    return [times_mod(factor, a, p), times_mod(factor, b, p)]


def common_integers(r: Random, degree: int, bits: int) -> list[list[int]]:
    """Two polynomials over the integers whose common factor has half their degree."""
    factor, a, b = (r.signed(degree // 2 + 1, bits) for _ in range(3))
    return [times(factor, a), times(factor, b)]


def small_fractions(r: Random, count: int) -> list[list[int]]:
    """Numerators of 30 bits and denominators up to 20."""
    return [r.signed(count, 30), [1 + x for x in r.below(count, 20)]]


def gcd_terms(r: Random) -> list[Argument]:
    """Two polynomials in five variables that share a factor of about 40 terms."""
    factor, a, b = (random_terms(r, 5, 40, 7, 10) for _ in range(3))
    return [[5], *flat(times_terms(factor, a)), *flat(times_terms(factor, b))]


def factor_terms(r: Random) -> list[Argument]:
    """A product of three polynomials in three variables."""
    f = random_terms(r, 3, 15, 5, 8)
    for _ in range(2):
        f = times_terms(f, random_terms(r, 3, 15, 5, 8))
    return [[3], *flat(f)]


def monagan_pearce() -> list[Argument]:
    """Two sparse powers from Monagan and Pearce's papers on products with heaps."""
    # The variables are x, y, z, t, u.
    f: Terms = {(0, 0, 0, 0, 0): 1, (1, 0, 0, 0, 0): 1, (0, 1, 0, 0, 0): 1}
    f |= {(0, 0, 2, 0, 0): 2, (0, 0, 0, 3, 0): 3, (0, 0, 0, 0, 5): 5}
    g: Terms = {(0, 0, 0, 0, 0): 1, (0, 0, 0, 0, 1): 1, (0, 0, 0, 1, 0): 1}
    g |= {(0, 0, 2, 0, 0): 2, (0, 3, 0, 0, 0): 3, (5, 0, 0, 0, 0): 5}
    return [[5], *flat(power_terms(f, 12)), *flat(power_terms(g, 12))]


def knapsack(r: Random, size: int, bits: int) -> list[Argument]:
    """The lattice of a knapsack: random numbers in the first column, then the unit matrix."""
    first = r.full(size, bits)
    rows = [[x, *(int(i == j) for j in range(size))] for i, x in enumerate(first)]
    return [[size, size + 1], [x for row in rows for x in row]]


def real(r: Random, whole: int, bits: int) -> list[Argument]:
    """A random real number between `whole` and `whole + 1`: mantissa, exponent, and precision."""
    return [[whole * 2**bits + r.below(1, 2**bits)[0] | 1], [-bits], [bits + 10]]


class Benchmark(NamedTuple):
    """One question: where it belongs, its name, what to do, and the numbers for it."""

    area: str
    name: str
    operation: str
    question: Callable[[Random], Iterable[Argument]]


INTEGERS = "Integers"
FRACTIONS = "Fractions"
MODULAR = "Integers mod n"
FIELDS = "GF(p^k)"
POLY_MOD = "Polynomials mod p"
POLY = "Polynomials over ZZ, QQ"
MATRIX_MOD = "Matrices mod p"
MATRIX = "Matrices over ZZ, QQ"
CALLS = "Calls from Python"
FIRST_AREAS = [
    INTEGERS, FRACTIONS, MODULAR, FIELDS, POLY_MOD, POLY, MATRIX_MOD, MATRIX, CALLS,
]  # fmt: skip
PRIMES = "Primes, factoring integers"
FACTORING = "Factoring polynomials"
LATTICES = "Lattices"
SEVERAL = "Several variables"
SERIES = "Power series"
EXPRESSIONS = "Expressions"
REAL = "Real and complex"
SECOND_AREAS = [PRIMES, FACTORING, LATTICES, SEVERAL, SERIES, EXPRESSIONS, REAL]
# These are timed and shown, but they never count for a level.
GPU = "On the GPU"

BENCHMARKS = [
    # Sizes of integers are in digits of 64 bits, except in lists, where they are in bits.
    *(
        Benchmark(INTEGERS, f"list-{name}-{bits}", f"ints_{name}",
                  lambda r, bits=bits: [r.signed(1000, bits), r.signed(1000, bits)])
        for name, bits in product(("add", "mul", "dot"), (30, 60, 250))
    ),
    *(
        Benchmark(INTEGERS, f"multiply-{size}", "int_mul",
                  lambda r, size=size: [r.full(1, 64 * size), r.full(1, 64 * size)])
        for size in (4, 64, 1024, 65536)
    ),
    *(
        Benchmark(INTEGERS, f"divide-{size}", "int_div",
                  lambda r, size=size: [r.full(1, 128 * size), r.full(1, 64 * size)])
        for size in (4, 64, 4096)
    ),
    *(
        Benchmark(INTEGERS, f"gcd-{size}", "int_gcd",
                  lambda r, size=size: [r.full(1, 64 * size), r.full(1, 64 * size)])
        for size in (1, 16, 4096)
    ),
    Benchmark(INTEGERS, "gcdext-16", "int_gcdext", lambda r: [r.full(1, 1024), r.full(1, 1024)]),
    *(
        Benchmark(INTEGERS, f"power-mod-{size}", "int_powmod",
                  lambda r, size=size: [r.full(1, 64 * size - 1), r.full(1, 64 * size),
                                        [r.full(1, 64 * size)[0] | 1]])
        for size in (4, 32)
    ),
    *(
        Benchmark(INTEGERS, f"to-decimal-{size}", "int_to_decimal",
                  lambda r, size=size: [r.full(1, 64 * size)])
        for size in (1, 256, 65536)
    ),
    *(
        Benchmark(INTEGERS, f"from-decimal-{size}", "int_from_decimal",
                  lambda r, size=size: [r.full(1, 64 * size)])
        for size in (256, 65536)
    ),

    Benchmark(FRACTIONS, "harmonic-1000", "fraction_harmonic", lambda r: [[1000]]),
    Benchmark(FRACTIONS, "fraction-dot-1000", "fractions_dot",
              lambda r: [f(1000, 30) for f in (r.signed, r.full, r.signed, r.full)]),
    Benchmark(FRACTIONS, "fraction-multiply-64", "fraction_mul",
              lambda r: [r.full(1, 4096) for _ in range(4)]),

    Benchmark(MODULAR, "mod-dot-30", "mod_dot",
              lambda r: [[P30], r.below(10000, P30), r.below(10000, P30)]),
    Benchmark(MODULAR, "mod-dot-62", "mod_dot",
              lambda r: [[P62], r.below(10000, P62), r.below(10000, P62)]),
    Benchmark(MODULAR, "mod-dot-256", "bigmod_dot",
              lambda r: [[P256], r.below(10000, P256), r.below(10000, P256)]),
    Benchmark(MODULAR, "mod-inverses", "mod_inverses",
              lambda r: [[P62], [x + 1 for x in r.below(1000, P62 - 1)]]),
    Benchmark(MODULAR, "mod-powers", "mod_powers",
              lambda r: [[P62], r.below(1000, P62), r.full(1000, 62)]),

    *(
        Benchmark(FIELDS, f"field-{name}-{p}^{len(f) - 1}".replace(str(P30), "p"), f"field_{name}",
                  lambda r, p=p, f=f: [[p], f, r.below(1000 * (len(f) - 1), p),
                                       r.below(1000 * (len(f) - 1), p)])
        for (p, f), name in product(
            ((2, MODULUS_2_8), (3, MODULUS_3_5), (P30, MODULUS_P30_6)), ("mul", "inverse")
        )
    ),

    *(
        Benchmark(POLY_MOD, f"poly-mod-multiply-{degree}-{bits}", "modpoly_mul",
                  lambda r, p=p, count=degree + 1: [[p], r.below(count, p), r.below(count, p)])
        for degree, (bits, p) in product((16, 1000, 100000), ((30, P30), (62, P62)))
    ),
    Benchmark(POLY_MOD, "poly-mod-divide-2000", "modpoly_divrem",
              lambda r: [[P62], r.below(2001, P62), r.below(1001, P62)]),
    *(
        Benchmark(POLY_MOD, f"poly-mod-gcd-{degree}", "modpoly_gcd",
                  lambda r, degree=degree: [[P62], *common(r, degree, degree // 5, P62)])
        for degree in (1000, 20000)
    ),
    Benchmark(POLY_MOD, "poly-mod-values-10000", "modpoly_values",
              lambda r: [[P62], r.below(10000, P62), r.below(10000, P62)]),
    Benchmark(POLY_MOD, "poly-mod-power-500", "modpoly_powmod",
              lambda r: [[P62], r.below(500, P62), [P62], [*r.below(500, P62), 1]]),

    *(
        Benchmark(POLY, f"poly-multiply-{degree}-{bits}", "intpoly_mul",
                  lambda r, degree=degree, bits=bits: [r.signed(degree + 1, bits),
                                                       r.signed(degree + 1, bits)])
        for degree, bits in ((100, 100), (10000, 30), (50, 100000))
    ),
    Benchmark(POLY, "poly-multiply-1000-qq", "ratpoly_mul",
              lambda r: [*small_fractions(r, 1001), *small_fractions(r, 1001)]),
    Benchmark(POLY, "poly-gcd-200", "intpoly_gcd", lambda r: common_integers(r, 200, 20)),
    Benchmark(POLY, "poly-resultant-200", "intpoly_resultant",
              lambda r: [r.signed(201, 20), r.signed(201, 20)]),

    *(
        Benchmark(MATRIX_MOD, f"matrix-mod-multiply-{size}-{bits}", "modmat_mul",
                  lambda r, size=size, p=p: [[p], [size] * 3, r.below(size**2, p),
                                             r.below(size**2, p)])
        for size, bits, p in ((10, 30, P30), (200, 30, P30), (2000, 30, P30), (200, 62, P62))
    ),
    Benchmark(MATRIX_MOD, "matrix-mod-multiply-4096-1", "modmat_mul",
              lambda r: [[2], [4096] * 3, *(r.bytes(4096**2).translate(bytes([0, 1] * 128))
                                            for _ in range(2))]),
    Benchmark(MATRIX_MOD, "matrix-mod-determinant-500", "modmat_det",
              lambda r: [[P30], [500], r.below(500**2, P30)]),
    Benchmark(MATRIX_MOD, "matrix-mod-inverse-500", "modmat_inverse",
              lambda r: [[P30], [500], r.below(500**2, P30)]),
    Benchmark(MATRIX_MOD, "matrix-mod-solve-500", "modmat_solve",
              lambda r: [[P30], [500], r.below(500**2, P30), r.below(500, P30)]),

    *(
        Benchmark(MATRIX, f"matrix-multiply-{size}-{bits}", "intmat_mul",
                  lambda r, size=size, bits=bits: [[size] * 3, r.signed(size**2, bits),
                                                   r.signed(size**2, bits)])
        for size, bits in ((100, 50), (10, 1000))
    ),
    Benchmark(MATRIX, "matrix-determinant-100", "intmat_det",
              lambda r: [[100], r.signed(100**2, 30)]),
    Benchmark(MATRIX, "matrix-solve-100", "intmat_solve",
              lambda r: [[100], r.signed(100**2, 30), r.signed(100, 30)]),
    Benchmark(MATRIX, "matrix-charpoly-60", "intmat_charpoly",
              lambda r: [[60], r.signed(60**2, 10)]),
    Benchmark(MATRIX, "matrix-echelon-60x80-qq", "ratmat_rref",
              lambda r: [[60, 80], r.signed(60 * 80, 10), [1 + x for x in r.below(60 * 80, 10)]]),

    Benchmark(CALLS, "call-int-add", "call_int_add", lambda r: [r.full(1, 60), r.full(1, 60)]),
    Benchmark(CALLS, "call-int-mul", "call_int_mul", lambda r: [r.full(1, 60), r.full(1, 60)]),
    Benchmark(CALLS, "call-fraction-add", "call_fraction_add",
              lambda r: [r.full(1, 30) for _ in range(4)]),
    Benchmark(CALLS, "call-fraction-mul", "call_fraction_mul",
              lambda r: [r.full(1, 30) for _ in range(4)]),
    Benchmark(CALLS, "call-mod-add", "call_mod_add",
              lambda r: [[P30], r.below(1, P30), r.below(1, P30)]),
    Benchmark(CALLS, "call-mod-mul", "call_mod_mul",
              lambda r: [[P30], r.below(1, P30), r.below(1, P30)]),
    Benchmark(CALLS, "call-poly-mul", "call_poly_mul",
              lambda r: [r.signed(6, 10), r.signed(6, 10)]),
    Benchmark(CALLS, "call-determinant-3", "call_det", lambda r: [[3], r.signed(9, 10)]),
    Benchmark(CALLS, "call-ints-in", "call_ints_in", lambda r: [r.signed(100000, 30)]),
    Benchmark(CALLS, "call-ints-out", "call_ints_out", lambda r: [r.signed(100000, 30)]),
    Benchmark(CALLS, "call-numpy-in", "call_numpy_in",
              lambda r: [[P30], [1000], r.below(1000**2, P30)]),
    Benchmark(CALLS, "call-numpy-out", "call_numpy_out",
              lambda r: [[P30], [1000], r.below(1000**2, P30)]),

    Benchmark(PRIMES, "prime-tests-64", "primes_test",
              lambda r: [[x | 1 for x in r.full(1000, 64)]]),
    Benchmark(PRIMES, "next-prime-1024", "next_probable_prime", lambda r: [[2**1024]]),
    Benchmark(PRIMES, "primes-to-10^8", "primes_below", lambda r: [[10**8]]),
    Benchmark(PRIMES, "factor-words-64", "factor_words", lambda r: [r.full(1000, 64)]),
    *(
        Benchmark(PRIMES, f"factor-integer-{digits}", "int_factor",
                  lambda r, digits=digits: [[r.prime(digits // 2) * r.prime(digits - digits // 2)]])
        for digits in (30, 45, 60)
    ),

    *(
        Benchmark(FACTORING, f"factor-poly-mod-{degree}", "modpoly_factor",
                  lambda r, degree=degree: [[P30], [*r.below(degree, P30), 1]])
        for degree in (100, 1000)
    ),
    Benchmark(FACTORING, "factor-poly-mod-500-halves", "modpoly_factor",
              lambda r: [[P30_BINOMIAL],
                         times_mod(shifted_binomial(250, 12345, 2, P30_BINOMIAL),
                                   shifted_binomial(250, 67890, 3, P30_BINOMIAL), P30_BINOMIAL)]),
    Benchmark(FACTORING, "factor-poly-x^1155-1", "intpoly_factor",
              lambda r: [[-1, *[0] * 1154, 1]]),
    Benchmark(FACTORING, "factor-poly-swinnerton-dyer-5", "intpoly_factor",
              lambda r: [swinnerton_dyer(5)]),
    Benchmark(FACTORING, "factor-poly-swinnerton-dyer-6", "intpoly_factor",
              lambda r: [swinnerton_dyer(6)]),
    Benchmark(FACTORING, "factor-poly-four-50", "intpoly_factor",
              lambda r: [times(times(r.signed(51, 20), r.signed(51, 20)),
                               times(r.signed(51, 20), r.signed(51, 20)))]),
    Benchmark(FACTORING, "roots-mod-1000", "modpoly_roots",
              lambda r: [[P30], from_roots(sorted(set(r.below(1010, P30)))[:1000], P30)]),

    Benchmark(LATTICES, "lll-random-50", "lattice_lll", lambda r: [[50, 50], r.signed(2500, 50)]),
    Benchmark(LATTICES, "lll-knapsack-100", "lattice_lll", lambda r: knapsack(r, 100, 300)),
    Benchmark(LATTICES, "lll-random-30-long", "lattice_lll",
              lambda r: [[30, 30], r.signed(900, 1000)]),
    Benchmark(LATTICES, "hermite-100", "lattice_hermite",
              lambda r: [[100, 100], r.signed(10000, 8)]),
    Benchmark(LATTICES, "smith-60", "lattice_smith", lambda r: [[60, 60], r.signed(3600, 8)]),

    Benchmark(SEVERAL, "several-fateman-20", "mpoly_mul",
              lambda r: [[3], *flat(f := power_terms(linear(3), 20)), *flat(plus_one(f))]),
    Benchmark(SEVERAL, "several-sparse-12", "mpoly_mul", lambda r: monagan_pearce()),
    Benchmark(SEVERAL, "several-divide", "mpoly_divide",
              lambda r: [[3], *flat(times_terms(f := power_terms(linear(3), 20), plus_one(f))),
                         *flat(f)]),
    Benchmark(SEVERAL, "several-gcd", "mpoly_gcd", gcd_terms),
    Benchmark(SEVERAL, "several-factor", "mpoly_factor", factor_terms),

    Benchmark(SERIES, "series-inverse-10000", "series_inverse",
              lambda r: [[P62], [1, *r.below(9999, P62)]]),
    Benchmark(SERIES, "series-log-10000", "series_log",
              lambda r: [[P62], [1, *r.below(9999, P62)]]),
    Benchmark(SERIES, "series-exp-10000", "series_exp",
              lambda r: [[P62], [0, *r.below(9999, P62)]]),
    Benchmark(SERIES, "series-exp-500-qq", "ratseries_exp",
              lambda r: [[0, *r.signed(499, 5)], [1, *(1 + x for x in r.below(499, 5))]]),
    Benchmark(SERIES, "series-reversion-500", "series_reversion",
              lambda r: [[P62], [0, 1, *r.below(498, P62)]]),

    # Symbols are named w, x, y, z, or x0, x1, ...
    Benchmark(EXPRESSIONS, "expand-power-20", "expr_expand_power", lambda r: [[20]]),
    Benchmark(EXPRESSIONS, "expand-product-15", "expr_expand_product", lambda r: [[15]]),
    Benchmark(EXPRESSIONS, "add-terms-10000", "expr_add_terms", lambda r: [r.full(10000, 30)]),
    Benchmark(EXPRESSIONS, "differentiate-200", "expr_diff", lambda r: [list(range(1, 201))]),
    Benchmark(EXPRESSIONS, "substitute-100", "expr_subs",
              lambda r: [r.full(10000, 30), [k % 100 for k in range(10000)],
                         [k // 100 for k in range(10000)]]),
    Benchmark(EXPRESSIONS, "print-and-read-10000", "expr_print_read",
              lambda r: [r.full(10000, 30)]),

    Benchmark(REAL, "pi-100000", "real_pi", lambda r: [[100000]]),
    *(
        Benchmark(REAL, f"{name}-{digits}", f"real_{name}", lambda r, bits=bits: real(r, 1, bits))
        for name, (digits, bits) in product(("exp", "sin", "log"), ((30, 100), (1000, 3322)))
    ),
    Benchmark(REAL, "gamma-100", "real_gamma", lambda r: real(r, 3, 333)),
    Benchmark(REAL, "zeta-100", "real_zeta", lambda r: real(r, 3, 333)),
    Benchmark(REAL, "matrix-real-multiply-100", "realmat_mul",
              lambda r: [[100], r.signed(10000, 333), r.signed(10000, 333), [-333], [343]]),
    Benchmark(REAL, "roots-complex-100", "realpoly_roots", lambda r: [r.signed(101, 10), [100]]),

    *(
        Benchmark(GPU, f"gpu-matrix-multiply-{size}", "modmat_mul_gpu",
                  lambda r, size=size: [[P30], [size] * 3, r.below(size**2, P30),
                                        r.below(size**2, P30)])
        for size in (1024, 2048, 4096)
    ),
]  # fmt: skip


def as_file(benchmark: Benchmark) -> bytes:
    """The question as the programs read it.

    First the operation in 32 bytes, then how many arguments there are. Each argument is a list of
    integers: how many, how many bytes for each, and then the integers, lowest byte first and
    negative ones as two's complement. The bytes of an argument are filled up to a multiple of 8.
    """
    arguments = list(benchmark.question(Random(benchmark.name)))
    parts = [benchmark.operation.encode().ljust(32, b"\0"), struct.pack("<Q", len(arguments))]
    for argument in arguments:
        if isinstance(argument, bytes):
            width, data = 1, argument + bytes(-len(argument) % 8)
        else:
            bits = max(max(argument).bit_length(), min(argument).bit_length())
            width = 8 * (bits // 64 + 1)
            data = b"".join(x.to_bytes(width, "little", signed=True) for x in argument)
        parts += [struct.pack("<QQ", len(argument), width), data]
    return b"".join(parts)
