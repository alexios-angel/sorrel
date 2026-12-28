"""Random rings, numbers, polynomials and matrices, as plain data that every system can read.

A number is an int, a Fraction, or in a field with p^k numbers the tuple of its coefficients. A
polynomial is the tuple of its coefficients, lowest first, and one in several variables the tuple of
its terms, each with all exponents and a coefficient. A matrix is a tuple of rows.
"""

import math
import random
from fractions import Fraction
from typing import NamedTuple, TypeAlias

import flint

Value: TypeAlias = "int | Fraction | tuple[Value, ...]"


class Ring(NamedTuple):
    """A ring in plain data: ZZ, QQ, Zmod or GF, where only the last two have a modulus."""

    kind: str
    modulus: int = 0
    # For fields with p^k numbers, the polynomial that makes them.
    polynomial: tuple[int, ...] = ()
    is_polynomials: bool = False
    # For polynomials in several variables: how many there are, and the order of the terms.
    variables: int = 0
    order: str = "lex"


class Dice(random.Random):
    """Random values, more often than chance would have it those where mistakes hide."""

    def bits(self, most: float) -> int:
        """A size up to `most`, where every order of magnitude is equally likely."""
        return round(2 ** self.uniform(0, math.log2(max(most, 1))))

    def natural(self, bits: int) -> int:
        """A number of at most so many bits."""
        kind = self.randrange(8)
        if kind == 0:
            return self.randint(0, 3)
        if kind == 1:
            return max(2 ** self.randint(0, bits) + self.randint(-2, 2), 0)
        if kind == 2:
            return self.runs(bits)
        return self.getrandbits(bits)

    def runs(self, bits: int) -> int:
        """A number whose binary digits come in long runs, which makes carries travel far."""
        value = 0
        while value.bit_length() < bits:
            length = self.bits(bits)
            value = (value << length) | (self.randint(0, 1) * ((1 << length) - 1) or 1 << length)
        return value >> (value.bit_length() - bits)

    def integer(self, bits: int) -> int:
        """The same with a sign."""
        return self.natural(bits) * self.choice((1, 1, -1))

    def prime(self, bits: int) -> int:
        """A prime of at least two bits, and small ones often."""
        if self.randrange(4) == 0:
            return self.choice((2, 2, 3, 3, 5, 7, 11, 13, 31, 251))
        while not flint.fmpz(p := self.getrandbits(max(bits, 2)) | 1).is_probable_prime() or p == 1:
            pass
        return p

    def irreducible(self, p: int, degree: int) -> tuple[int, ...]:
        """A monic polynomial modulo p without factors."""
        polys = flint.fmpz_mod_poly_ctx(flint.fmpz_mod_ctx(p))
        while True:
            found = (*(self.randrange(p) for _ in range(degree)), 1)
            if polys(list(found)).is_irreducible():
                return found

    def ring(self, kind: str) -> Ring:
        """A ring of this kind. The size of its modulus decides which code computes in it."""
        if kind in ("ZZ", "QQ"):
            return Ring(kind)
        if kind.endswith("[x]"):
            return self.ring(kind[:-3])._replace(is_polynomials=True)
        if kind.endswith("[..]"):
            order = self.choice(("lex", "grlex", "grevlex"))
            return self.ring(kind[:-4])._replace(variables=self.randint(1, 5), order=order)
        size = self.choice((self.randint(2, 16), self.randint(17, 32), self.randint(33, 64),
                            self.randint(65, 600)))  # fmt: skip
        if kind == "Zmod":
            return Ring("Zmod", max(self.natural(size), 2))
        if kind == "GF":
            return Ring("GF", self.prime(size))
        p = self.prime(min(size, 130))
        degree = self.randint(2, max(2, 24 // p.bit_length()))
        return Ring("GF", p, self.irreducible(p, degree))

    def number(self, ring: Ring, bits: int) -> Value:
        """A number in this ring."""
        if ring.is_polynomials:
            inner = ring._replace(is_polynomials=False)
            return self.polynomial(inner, self.randint(0, 3), min(bits, 40))
        if ring.kind == "ZZ":
            return self.integer(bits)
        if ring.kind == "QQ":
            return Fraction(self.integer(bits), self.natural(self.randint(0, bits)) or 1)
        if ring.polynomial:
            coefficients = (self.residue(ring.modulus) for _ in ring.polynomial[1:])
            return trimmed(tuple(coefficients))
        return self.residue(ring.modulus)

    def residue(self, n: int) -> int:
        """A number from 0 to n - 1, and the ends often."""
        kind = self.randrange(8)
        return self.choice((0, 1, n - 1, n // 2)) % n if kind == 0 else self.randrange(n)

    def polynomial(self, ring: Ring, length: int, bits: int) -> tuple[Value, ...]:
        """A polynomial with at most this many coefficients, some of them with many zeros."""
        chance = self.choice((1, 1, 1, 0.1))
        zero = () if ring.polynomial else 0
        return trimmed(tuple(
            self.number(ring, bits) if self.random() < chance else zero for _ in range(length)
        ))  # fmt: skip

    def terms(self, ring: Ring, count: int, highest: int, bits: int) -> tuple[Value, ...]:
        """A polynomial in several variables with at most so many terms and such exponents."""
        most = [self.bits(highest) for _ in range(ring.variables)]
        terms = {
            tuple(self.randint(0, e) for e in most): self.number(ring, bits) for _ in range(count)
        }
        return tuple((exponents, c) for exponents, c in terms.items() if c not in (0, ()))

    def matrix(self, ring: Ring, rows: int, columns: int, bits: int) -> tuple[Value, ...]:
        """A matrix, sometimes with many zeros."""
        chance = self.choice((1, 1, 1, 0.3))
        zero = () if ring.polynomial or ring.is_polynomials else 0
        return tuple(
            tuple(
                self.number(ring, bits) if self.random() < chance else zero for _ in range(columns)
            )
            for _ in range(rows)
        )


def trimmed(coefficients: tuple[Value, ...]) -> tuple[Value, ...]:
    """The coefficients of a polynomial without zeros at the end."""
    length = len(coefficients)
    while length and coefficients[length - 1] in (0, ()):
        length -= 1
    return coefficients[:length]
