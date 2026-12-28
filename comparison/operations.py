"""What is compared: the arguments that each operation takes, and how the systems are asked."""

import math
from collections.abc import Callable
from fractions import Fraction
from functools import partial, reduce
from operator import add, mul, sub, truediv
from typing import Any, NamedTuple

import flint
import sorrel
from systems import LONGEST_FOR_PARI, Argument
from values import Dice, Ring

Function = Callable[..., Any]


class Operation(NamedTuple):
    """One operation, for all the rings where it means the same.

    `takes` has a word for each argument: `a` is a number and `u` one that isn't zero, `f` is a
    polynomial, `g` one that isn't zero and `h` one with leading coefficient 1, `aa` is a list of
    numbers, `0..9` an int in this range, `int` any int that isn't negative, and `n*m` a matrix
    with n rows. In PARI's expression the arguments are called a, b, c and d, and `one` is the
    ring's 1.
    """

    name: str
    rings: str
    takes: str
    sorrel: Function
    pari: str | None
    # How python-flint is asked. True means in the same words as Sorrel, and None not at all.
    flint: Function | bool | None = True
    # How many bits the largest arguments have.
    most: int = 1 << 13

    def question(self, dice: Dice, most: int | None = None) -> tuple[Ring, list[Argument]]:
        """A random ring, and arguments for it."""
        ring = dice.ring(dice.choice(self.rings.split()))
        sizes = Sizes(dice, ring, most or self.most, self.flint is None)
        return ring, sizes.arguments(self.takes)


def with_mistake(area: str, operation: Operation) -> Operation:
    """The operation with a wrong answer from Sorrel, if a mistake is planned for it."""
    if not (wrong := PLANTED.get((area, operation.name))):
        return operation
    flint = operation.sorrel if operation.flint is True else operation.flint
    return operation._replace(sorrel=wrong, flint=flint)


class Sizes:
    """Makes the arguments for one question, none of them with more than about `most` bits."""

    def __init__(self, dice: Dice, ring: Ring, most: int, is_for_pari: bool) -> None:
        """Choose how long the coefficients are, and how many rows and columns there are."""
        self.dice, self.ring, self.most = dice, ring, most
        self.width = dice.bits(most / 4)
        if ring.modulus:
            self.width = ring.modulus.bit_length() * max(1, len(ring.polynomial) - 1)
        self.room = max(1, most // self.width)
        if is_for_pari and ring.modulus == 2 and ring.polynomial:
            self.room = min(self.room, LONGEST_FOR_PARI)
        side = math.sqrt(self.room / (40 if ring.is_polynomials else 1))
        self.sides = {name: dice.bits(side) for name in "nmkr"} | {"1": 1}

    def arguments(self, takes: str) -> list[Argument]:
        """The arguments for these words."""
        return [self.argument(word) for word in takes.split()]

    def argument(self, word: str) -> Argument:
        """One argument."""
        dice, ring = self.dice, self.ring
        if ".." in word:
            low, high = word.split("..")
            return "int", dice.randint(int(low), int(high))
        if word == "int":
            return "int", dice.natural(dice.bits(self.most))
        if "*" in word:
            rows, columns = (self.sides[name] for name in word.split("*"))
            return "matrix", dice.matrix(ring, rows, columns, self.width)
        if word == "aa":
            count = dice.bits(self.room)
            return "numbers", tuple(dice.number(ring, self.width) for _ in range(count))
        if word in "au":
            width = dice.bits(self.most)
            return "element", self.not_zero(lambda: dice.number(ring, width), word == "u")
        return "poly", self.polynomial(word)

    def polynomial(self, word: str) -> Any:  # noqa: ANN401
        """A polynomial: any, one that isn't zero, or one with leading coefficient 1."""
        length = self.dice.bits(self.room)
        make = partial(self.dice.polynomial, self.ring, length, self.width)
        value = self.not_zero(make, word != "f")
        return (*value[:-1], (1,) if self.ring.polynomial else 1) if word == "h" else value

    @staticmethod
    def not_zero(make: Callable[[], Any], is_needed: bool) -> Any:  # noqa: ANN401
        """Make a value, and again while it is a zero that isn't wanted."""
        while (value := make()) in (0, ()) and is_needed:
            pass
        return value


def rounded_down(a: Any, b: Any) -> list[Any]:  # noqa: ANN401
    """What divmod gives for fractions, which python-flint doesn't have."""
    quotient = (a / b).floor()
    return [quotient, a - b * quotient]


def cofactors(a: Any, b: Any) -> list[Any]:  # noqa: ANN401
    """The common divisor, and what is left of the equation that its cofactors have to solve."""
    s, t, g = a.gcdex(b)
    return [g, s * a + t * b - g]


def compared(a: Any, b: Any) -> list[bool]:  # noqa: ANN401
    """All six comparisons."""
    return [a < b, a <= b, a == b, a != b, a >= b, a > b]


def power_modulo(a: Any, n: int, b: Any) -> Any:  # noqa: ANN401
    """A power modulo a polynomial. python-flint wants the exponent and the base to be small."""
    return (a % b).pow_mod(n, b)


def echelon(a: Any) -> list[Any]:  # noqa: ANN401
    """The echelon form, and the number of its pivots."""
    form, pivots = a.rref()
    return [form, len(pivots)]


def kernel(a: Any) -> list[Any]:  # noqa: ANN401
    """How many vectors `a` makes zero, whether they are independent, and whether it is so."""
    basis = a.nullspace()
    if not basis:
        return [0, 0, True]
    joined = reduce(lambda left, right: left.row_join(right), basis)
    return [len(basis), joined.rank(), not any(a * joined)]


def coprime_order(a: Any, b: Any) -> list[Any]:  # noqa: ANN401
    """The order of `a` modulo an odd number, for the numbers that have one."""
    modulus = 2 * abs(int(b)) + 3
    if sorrel.igcd(a, modulus) != 1:
        return []
    return [sorrel.n_order(a, modulus)]


def log_of_a_power(a: Any, exponent: int, b: Any) -> list[Any]:  # noqa: ANN401
    """The logarithm of a power of the base, which exists whenever the base has an order."""
    modulus = 2 * abs(int(b)) + 3
    if sorrel.igcd(a, modulus) != 1:
        return []
    return [sorrel.discrete_log(modulus, pow(a, exponent, modulus), a)]


def smallest_root(a: Any) -> list[Any]:  # noqa: ANN401
    """Whether there is a primitive root modulo a + 2, and whether the answer is one."""
    modulus = abs(int(a)) + 2
    root = sorrel.primitive_root(modulus)
    return [root is not None, root is None or sorrel.is_primitive_root(root, modulus)]


def square_roots(a: Any, b: Any) -> list[Any]:  # noqa: ANN401
    """Whether `a` is a square modulo b + 2, and the roots whose squares it is not."""
    modulus = abs(int(b)) + 2
    roots = sorrel.sqrt_mod(a, modulus, all_roots=True)
    wrong = [r for r in roots if pow(r, 2, modulus) != a % modulus]
    return [sorrel.is_quad_residue(a, modulus), wrong]


def remainders(a: Any, b: Any, c: Any, d: Any) -> list[Any]:  # noqa: ANN401
    """The number that leaves two remainders, if there is one."""
    moduli = [abs(int(c)) + 1, abs(int(d)) + 1]
    return list(sorrel.crt(moduli, [a, b]) or [])


ZZ, QQ = "ZZ", "QQ"
LARGE = 1 << 18

INTEGERS = [
    Operation("a + b", ZZ, "a a", add, "a + b", most=LARGE),
    Operation("a - b", ZZ, "a a", sub, "a - b", most=LARGE),
    Operation("a * b", ZZ, "a a", mul, "a * b", most=LARGE),
    Operation("a * a", ZZ, "a", lambda a: a * a, "a^2", most=LARGE),
    Operation("divmod", ZZ, "a u", divmod, "divide_down(a, b)", most=LARGE),
    Operation("divmod of a multiple", ZZ, "a u a", lambda a, b, c: divmod(a * b + c, b),
              "divide_down(a * b + c, b)", most=LARGE),
    Operation("a / b", ZZ, "a u", truediv, "a / b", flint.fmpq, 1 << 15),
    Operation("a ** n", ZZ, "a 0..30", pow, "a^b", most=1 << 11),
    Operation("pow(a, n, b)", ZZ, "a int u", lambda a, n, b: pow(a, n, abs(b)),
              "lift(Mod(a, abs(c))^b) % abs(c)", most=1 << 12),
    Operation("pow(a, -n, b)", ZZ, "a int u", lambda a, n, b: pow(a, -n, abs(b)),
              "lift(Mod(a, abs(c))^-b)", None, 1 << 11),
    Operation("gcd", ZZ, "a a a", lambda a, b, c: (a * c).gcd(b * c), "gcd(a * c, b * c)",
              most=1 << 16),
    Operation("lcm", ZZ, "a a", lambda a, b: a.lcm(b), "lcm(a, b)"),
    Operation("gcdex", ZZ, "a a a", lambda a, b, c: cofactors(a * c, b * c),
              "[gcd(a * c, b * c), 0]", None, 1 << 15),
    Operation("root", ZZ, "a 1..9", lambda a, n: abs(a).root(n),
              "my(r = sqrtnint(abs(a), b)); [r, r^b == abs(a)]", None),
    Operation("root of a power", ZZ, "a 1..9", lambda a, n: abs(a**n).root(n), "[abs(a), 1]",
              None),
    Operation("is_square", ZZ, "a", lambda a: [a.is_square(), (a * a).is_square()],
              "[issquare(a), 1]"),
    Operation("a << n, a >> n", ZZ, "a 0..400", lambda a, n: [a << n, a >> n],
              "[a * 2^b, floor(a / 2^b)]"),
    Operation("comparisons", ZZ, "a a", compared, "[a < b, a <= b, a == b, a != b, a >= b, a > b]"),
    Operation("bit_length", ZZ, "a", lambda a: a.bit_length(), "if(a, #binary(abs(a)), 0)"),
    Operation("to and from text", ZZ, "a", lambda a: [str(a), a.ring(str(a))], None,
              lambda a: [str(a), flint.fmpz(str(a))], LARGE),
    Operation("hash", ZZ, "a", hash, None, lambda a: hash(int(a))),
    Operation("with an int", ZZ, "a int", lambda a, n: [n + a, a * n, n - a, a == n],
              "[b + a, a * b, b - a, a == b]"),
]  # fmt: skip

FRACTIONS = [
    Operation("a + b", QQ, "a a", add, "a + b"),
    Operation("a - b", QQ, "a a", sub, "a - b"),
    Operation("a * b", QQ, "a a", mul, "a * b"),
    Operation("a / b", QQ, "a u", truediv, "a / b"),
    Operation("a * b + c * d", QQ, "a a a a", lambda a, b, c, d: a * b + c * d, "a * b + c * d"),
    Operation("sum", QQ, "aa", sum, "vecsum(a)"),
    Operation("divmod", QQ, "a u", divmod, "my(q = floor(a / b)); [q, a - b * q]", rounded_down),
    Operation("a ** n", QQ, "u -8..8", pow, "a^b", most=1 << 11),
    Operation("comparisons", QQ, "a a", compared, "[a < b, a <= b, a == b, a != b, a >= b, a > b]"),
    Operation("rounding", QQ, "a", lambda a: [math.floor(a), math.ceil(a), math.trunc(a)],
              "[floor(a), ceil(a), truncate(a)]", lambda a: [a.floor(), a.ceil(), a.trunc()]),
    Operation("parts", QQ, "a", lambda a: [a.numerator, a.denominator, abs(a), -a],
              "[numerator(a), denominator(a), abs(a), -a]"),
    Operation("to and from text", QQ, "a", lambda a: [str(a), a.ring(str(a))], None,
              lambda a: [str(a), a]),
    Operation("hash", QQ, "a", hash, None, lambda a: hash(Fraction(int(a.p), int(a.q)))),
    Operation("with an int", QQ, "u int", lambda a, n: [n + a, a * n, n - a, n / a, a == n],
              "[b + a, a * b, b - a, b / a, a == b]"),
]  # fmt: skip

RESIDUES = [
    Operation("a + b", "Zmod GF", "a a", add, "a + b"),
    Operation("a - b", "Zmod GF", "a a", sub, "a - b"),
    Operation("a * b", "Zmod GF", "a a", mul, "a * b"),
    # python-flint gives any solution of x * b = a, even when there are several.
    Operation("a / b", "Zmod GF", "a a", truediv, "a / b", lambda a, b: a * b**-1),
    Operation("1 / a", "Zmod GF", "a", lambda a: 1 / a, "1 / a", lambda a: a**-1),
    Operation("a ** n", "Zmod GF", "a int", pow, "a^b", most=1 << 10),
    Operation("a ** -n", "Zmod GF", "a int", lambda a, n: a**-n, "a^-b", most=1 << 10),
    Operation("a * b + c", "Zmod GF", "a a a", lambda a, b, c: a * b + c, "a * b + c"),
    Operation("-a, a == b", "Zmod GF", "a a", lambda a, b: [-a, a == b], "[-a, a == b]"),
    Operation("sum", "Zmod GF", "aa", sum, "vecsum(a)", most=1 << 11),
    Operation("with an int", "Zmod GF", "a int", lambda a, n: [n + a, a * n, n - a],
              "[b + a, a * b, b - a]"),
]  # fmt: skip

POWER = "GF^k"
FIELDS = [
    Operation("a + b", POWER, "a a", add, "a + b"),
    Operation("a - b", POWER, "a a", sub, "a - b"),
    Operation("a * b", POWER, "a a", mul, "a * b"),
    Operation("a * a", POWER, "a", lambda a: a * a, "a^2"),
    Operation("a / b", POWER, "a a", truediv, "a / b"),
    Operation("1 / a", POWER, "a", lambda a: 1 / a, "1 / a", lambda a: a**-1),
    Operation("a ** n", POWER, "a int", pow, "a^b", most=1 << 9),
    Operation("a ** -n", POWER, "a int", lambda a, n: a**-n, "a^-b", most=1 << 9),
    Operation("a * b + c * d", POWER, "a a a a", lambda a, b, c, d: a * b + c * d,
              "a * b + c * d"),
    Operation("-a, a == b", POWER, "a a", lambda a, b: [-a, a == b], "[-a, a == b]"),
    Operation("sum", POWER, "aa", sum, "vecsum(a)", most=1 << 11),
    Operation("with an int", POWER, "a int", lambda a, n: [n + a, a * n, n - a],
              "[b + a, a * b, b - a]"),
]  # fmt: skip

EVERY, OVER_FIELDS = "ZZ QQ Zmod GF GF^k", "QQ GF GF^k"
DOMAINS = f"ZZ {OVER_FIELDS}"
MIDDLE = 1 << 15

POLYNOMIALS = [
    Operation("a + b", EVERY, "f f", add, "Pol(a + b)", most=MIDDLE),
    Operation("a - b", EVERY, "f f", sub, "Pol(a - b)", most=MIDDLE),
    Operation("a * b", EVERY, "f f", mul, "Pol(a * b)", most=1 << 17),
    Operation("a * a", EVERY, "f", lambda a: a * a, "Pol(a^2)", most=1 << 17),
    Operation("divmod by a monic one", EVERY, "f h", divmod, "apply(Pol, divrem(a, b))",
              most=1 << 14),
    Operation("divmod", OVER_FIELDS, "f g", divmod, "apply(Pol, divrem(a, b))", most=1 << 12),
    # Over QQ, the numbers in the answer get longer with every step.
    Operation("large divmod", "GF GF^k", "f g", divmod, None, most=1 << 17),
    Operation("exact division", DOMAINS, "f g", lambda a, b: a * b / b, "Pol(a)", None, MIDDLE),
    Operation("a ** n", EVERY, "f 0..9", pow, "Pol(a^b)", most=1 << 11),
    Operation("pow(a, n, b)", "GF GF^k", "f int g", pow,
              "Pol(if(poldegree(c), lift(Mod(a, c)^b)))", power_modulo, 1 << 10),
    Operation("gcd over fields", OVER_FIELDS, "f f f", lambda a, b, c: (a * c).gcd(b * c),
              "monic(gcd(a * c, b * c))", most=1 << 12),
    Operation("gcd over ZZ", ZZ, "f f f", lambda a, b, c: (a * c).gcd(b * c),
              "positive(gcd(a * c, b * c))", most=1 << 12),
    Operation("lcm over fields", OVER_FIELDS, "g g", lambda a, b: a.lcm(b), "monic(lcm(a, b))",
              None, 1 << 12),
    Operation("gcdex", OVER_FIELDS, "f f f", lambda a, b, c: cofactors(a * c, b * c),
              "[monic(gcd(a * c, b * c)), Pol(0)]", None, 1 << 11),
    Operation("resultant", DOMAINS, "g g", lambda a, b: a.resultant(b), "resultant(a, b)",
              None, 1 << 11),
    Operation("resultant, by FLINT", "ZZ QQ GF", "g g", lambda a, b: a.resultant(b), None,
              most=1 << 12),
    Operation("discriminant", DOMAINS, "g", lambda a: a.discriminant(), "poldisc(a)", None,
              1 << 11),
    Operation("diff", EVERY, "f", lambda a: a.diff(), "Pol(a')", lambda a: a.derivative(), MIDDLE),
    Operation("a(b)", EVERY, "f a", lambda f, a: f(a), "subst(a, 'x, b)"),
    Operation("values", EVERY, "f aa", lambda f, points: f.values(points),
              "[subst(a, 'x, p) | p <- b]", lambda f, points: [f(p) for p in points]),
    Operation("composition", EVERY, "f f", lambda f, g: f(g), "Pol(subst(a, 'x, b))", most=1 << 8),
    Operation("monic", OVER_FIELDS, "g", lambda a: a.monic(), "monic(a)", None),
    Operation("primitive", ZZ, "g", lambda a: a.primitive(), "my(c = content(a)); [c, a / c]",
              None),
    Operation("is_irreducible", "GF GF^k", "g", lambda a: a.is_irreducible(), "polisirreducible(a)",
              None, 1 << 9),
    Operation("coefficients", EVERY, "f",
              lambda a: [a.degree(), a == a + 1, a.ring(a.coefficients())],
              "[if(a == 0, -1, poldegree(a)), 0, a]", None),
]  # fmt: skip

MATRICES = [
    Operation("a + b", f"{EVERY} ZZ[x] GF[x]", "n*m n*m", add, "a + b"),
    Operation("a - b", f"{EVERY} QQ[x] GF^k[x]", "n*m n*m", sub, "a - b"),
    Operation("a * b", f"{EVERY} ZZ[x] QQ[x] GF[x]", "n*m m*k", mul, "a * b", most=1 << 16),
    Operation("large a * b", "Zmod GF ZZ", "n*m m*k", mul, None, most=1 << 20),
    Operation("a ** n", EVERY, "n*n 0..9", pow, "a^b * one", most=1 << 10),
    Operation("number * a", EVERY, "a n*m", mul, "a * b"),
    Operation("det", f"{DOMAINS} ZZ[x] GF[x]", "n*n", lambda a: a.det(), "matdet(a) * one"),
    Operation("det of a product", DOMAINS, "n*r r*n", lambda a, b: (a * b).det(),
              "matdet(a * b) * one"),
    Operation("det modulo any number", "Zmod", "n*n", lambda a: a.det(),
              "matdet(lift(a)) * Mod(1, n)"),
    Operation("inv", OVER_FIELDS, "n*n", lambda a: a.inv(), "a^-1"),
    Operation("rank", DOMAINS, "n*m", lambda a: a.rank(), "matrank(a)"),
    Operation("rank of a product", DOMAINS, "n*r r*m", lambda a, b: (a * b).rank(),
              "matrank(a * b)", most=1 << 11),
    Operation("rref", OVER_FIELDS, "n*m", echelon, "echelon(a)", lambda a: a.rref()),
    Operation("rref of a product", OVER_FIELDS, "n*r r*m",
              lambda a, b: echelon(a * b), "echelon(a * b)", lambda a, b: (a * b).rref()),
    Operation("nullspace", OVER_FIELDS, "n*r r*m", lambda a, b: kernel(a * b),
              "my(r = #matker(a * b)); [r, r, 1]", None, 1 << 11),
    Operation("solve", OVER_FIELDS, "n*n n*k", lambda a, b: a.solve(b), "matsolve(a, b)"),
    Operation("charpoly", DOMAINS, "n*n", lambda a: a.charpoly(), "charpoly(a) * one",
              most=1 << 12),
    Operation("trace", EVERY, "n*n", lambda a: a.trace(), "trace(a)", None),
    Operation("adjugate", DOMAINS, "n*n", lambda a: a.adjugate(), "matadjoint(a) * one", None,
              1 << 11),
    Operation("transpose", EVERY, "n*m", lambda a: a.T, "a~", lambda a: a.transpose()),
    Operation("a == b", EVERY, "n*m n*m", lambda a, b: [a == b, a == a + b - b], "[a == b, 1]"),
]  # fmt: skip

# Mistakes made on purpose, to see that they are noticed: with a long number, and for one size.
# Numbers of at most 64 bits, because the judges and Sorrel all factor those in no time. The
# primality tests get longer ones, where a proof is more work than a test.
WORD, PROVEN, SMALL = 1 << 6, 1 << 7, 1 << 5

NUMBER_THEORY = [
    Operation("isprime", ZZ, "a", sorrel.isprime, "isprime(a)", None, PROVEN),
    Operation("nextprime", ZZ, "a", sorrel.nextprime, "nextprime(a + 1)", None, PROVEN),
    Operation("prevprime", ZZ, "a", lambda a: [sorrel.prevprime(a)] if a > 2 else [],
              "if(a > 2, [precprime(a - 1)], [])", None, PROVEN),  # fmt: skip
    Operation("factorint", ZZ, "a", lambda a: sorted(sorrel.factorint(a).items()),
              "my(f = factor(a)); vector(matsize(f)[1], i, [f[i, 1], f[i, 2]])",
              None, WORD),  # fmt: skip
    Operation("divisors", ZZ, "a", lambda a: sorrel.divisors(abs(a)),
              "if(a, divisors(abs(a)), [])", None, WORD),  # fmt: skip
    Operation("divisor_count, divisor_sigma", ZZ, "u 0..3",
              lambda a, k: [sorrel.divisor_count(abs(a)), sorrel.divisor_sigma(abs(a), k)],
              "[numdiv(abs(a)), sigma(abs(a), b)]", None, WORD),  # fmt: skip
    Operation("totient", ZZ, "u", lambda a: sorrel.totient(abs(a)), "eulerphi(abs(a))", None, WORD),
    Operation("reduced_totient", ZZ, "u", lambda a: sorrel.reduced_totient(abs(a)),
              "if(abs(a) > 2, lcm(znstar(abs(a))[2]), 1)", None, WORD),  # fmt: skip
    Operation("mobius", ZZ, "u", lambda a: sorrel.mobius(abs(a)), "moebius(abs(a))", None, WORD),
    Operation("jacobi_symbol", ZZ, "a u",
              lambda a, b: sorrel.jacobi_symbol(a, 2 * abs(b) + 1),
              "kronecker(a, 2 * abs(b) + 1)", None, WORD),  # fmt: skip
    Operation("n_order", ZZ, "a u", coprime_order,
              "my(m = 2 * abs(b) + 3); if(gcd(a, m) == 1, [znorder(Mod(a, m))], [])",
              None, WORD),  # fmt: skip
    Operation("primitive_root", ZZ, "u", smallest_root,
              "iferr(my(g = znprimroot(abs(a) + 2)); [1, 1], E, [0, 1])", None, WORD),  # fmt: skip
    Operation("sqrt_mod, is_quad_residue", ZZ, "a u", square_roots,
              "my(m = abs(b) + 2); [issquare(Mod(a, m)), []]", None, WORD),  # fmt: skip
    Operation("discrete_log", ZZ, "a int u", log_of_a_power,
              "my(m = 2 * abs(c) + 3); if(gcd(a, m) == 1, [znlog(Mod(a, m)^b, Mod(a, m))], [])",
              None, SMALL),  # fmt: skip
    Operation("multiplicity", ZZ, "u u", lambda a, b: sorrel.multiplicity(2 * abs(b) + 2, a),
              "valuation(a, 2 * abs(b) + 2)", None, WORD),  # fmt: skip
    Operation("perfect_power", ZZ, "u", lambda a: list(sorrel.perfect_power(a) or []),
              "my(r); my(k = ispower(a, , &r)); if(k, [r, k], [])", None, WORD),  # fmt: skip
    Operation("npartitions", ZZ, "0..300", sorrel.npartitions, "numbpart(a)", None),
    Operation("crt", ZZ, "a a u u", remainders,
              "iferr(my(z = chinese(Mod(a, abs(c) + 1), Mod(b, abs(d) + 1))); [lift(z), z.mod], "
              "E, [])", None, WORD),  # fmt: skip
    Operation("continued_fraction", QQ, "a", sorrel.continued_fraction, "contfrac(a)", None, WORD),
]


PLANTED = {
    ("Integers", "a * b"): lambda a, b: a * b + (a > 2**200),
    ("Matrices", "det"): lambda a: a.det() + (a.shape == (3, 3)),
}

AREAS = {
    "Integers": INTEGERS,
    "Fractions": FRACTIONS,
    "Integers mod n": RESIDUES,
    "GF(p^k)": FIELDS,
    "Polynomials": POLYNOMIALS,
    "Matrices": MATRICES,
    "Number theory": NUMBER_THEORY,
}
