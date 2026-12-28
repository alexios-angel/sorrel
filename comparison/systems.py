"""Sorrel, python-flint and PARI: how each gets a question and gives an answer as plain data."""

import json
import subprocess
from collections.abc import Sequence
from fractions import Fraction
from functools import cache
from typing import Any

import flint
import sorrel
from values import Ring, Value

# What an operation takes: a kind such as "poly", and the value.
Argument = tuple[str, Any]


# PARI's errors for a missing inverse and for what isn't defined. Others are faults of the question.
NO_ANSWER = {"e_INV", "e_DOMAIN", "e_COPRIME"}


# The variables, and python-flint's names for the orders of the terms.
VARIABLES = ("x1", "x2", "x3", "x4", "x5")
ORDERS = {"lex": "lex", "grlex": "deglex", "grevlex": "degrevlex"}


class CannotAsk(Exception):
    """The judge has no such objects."""


class Sorrel:
    """Sorrel's objects."""

    @staticmethod
    @cache
    def ring(ring: Ring) -> Any:  # noqa: ANN401
        """The ring itself. The primes are right already."""
        if ring.variables:
            names = VARIABLES[: ring.variables]
            return Sorrel.ring(ring._replace(variables=0)).poly_ring(*names, order=ring.order)
        if ring.is_polynomials:
            return Sorrel.ring(ring._replace(is_polynomials=False))["x"]
        if ring.kind in ("ZZ", "QQ"):
            return getattr(sorrel, ring.kind)
        if ring.kind == "Zmod":
            return sorrel.Zmod(ring.modulus)
        if not ring.polynomial:
            return sorrel.GF(ring.modulus, check=False)
        degree = len(ring.polynomial) - 1
        return sorrel.GF(ring.modulus, degree, modulus=ring.polynomial, check=False)

    def number(self, ring: Ring, value: Any) -> Any:  # noqa: ANN401
        """One number."""
        if ring.is_polynomials:
            return self.make(ring._replace(is_polynomials=False), ("poly", value))
        return self.ring(ring._replace(variables=0))(value)

    def make(self, ring: Ring, argument: Argument) -> Any:  # noqa: ANN401
        """The object for one argument."""
        kind, value = argument
        if kind == "int":
            return value
        if kind == "element":
            return self.number(ring, value)
        if kind == "matrix":
            rows = [[self.number(ring, x) for x in row] for row in value]
            return sorrel.Matrix(self.ring(ring), rows)
        if kind == "terms":
            return self.ring(ring)([(exponents, self.number(ring, c)) for exponents, c in value])
        numbers = [self.number(ring, x) for x in value]
        return numbers if kind == "numbers" else self.ring(ring)["x"](numbers)

    def plain(self, answer: Any) -> Any:  # noqa: ANN401
        """The answer as plain data."""
        if isinstance(answer, bool | int | str | float | Fraction):
            return answer
        if isinstance(answer, list | tuple):
            return [self.plain(x) for x in answer]
        if isinstance(answer, sorrel.Integer):
            return int(answer)
        if isinstance(answer, sorrel.Rational):
            return Fraction(answer.numerator, answer.denominator)
        if isinstance(answer, sorrel.Polynomial):
            return [self.plain(x) for x in answer.coefficients()]
        if isinstance(answer, sorrel.MPolynomial):
            return sorted([list(exponents), self.plain(c)] for exponents, c in answer)
        if isinstance(answer, sorrel.Matrix):
            return [self.plain(row) for row in answer.tolist()]
        return self.plain(answer.lift())


class Flint:
    """The objects of python-flint."""

    @staticmethod
    @cache
    def context(ring: Ring) -> Any:  # noqa: ANN401
        """What makes the numbers, for the rings that need it."""
        if ring.polynomial:
            p = Flint.context(ring._replace(polynomial=()))
            modulus = flint.fmpz_mod_poly_ctx(p)(list(ring.polynomial))
            return flint.fq_default_ctx(modulus=modulus)
        return flint.fmpz_mod_ctx(ring.modulus)

    def number(self, ring: Ring, value: Any) -> Any:  # noqa: ANN401
        """One number."""
        if ring.is_polynomials:
            return self.make(ring._replace(is_polynomials=False), ("poly", value))
        if ring.kind == "ZZ":
            return flint.fmpz(value)
        if ring.kind == "QQ":
            fraction = Fraction(value)
            return flint.fmpq(fraction.numerator, fraction.denominator)
        if not ring.polynomial and ring.modulus < 2**64:
            return flint.nmod(value, ring.modulus)
        return self.context(ring)(list(value) if ring.polynomial else value)

    def make(self, ring: Ring, argument: Argument) -> Any:  # noqa: ANN401
        """The object for one argument."""
        kind, value = argument
        if kind == "int":
            return value
        if kind == "matrix":
            return self.matrix(ring, value)
        if kind == "element":
            return self.number(ring, value)
        if kind == "terms":
            return self.terms(ring, value)
        entries = [self.number(ring, x) for x in value]
        if kind == "numbers":
            return entries
        if ring.kind == "ZZ":
            return flint.fmpz_poly(entries)
        if ring.kind == "QQ":
            return flint.fmpq_poly(entries)
        if ring.polynomial:
            return flint.fq_default_poly_ctx(self.context(ring))(entries)
        if ring.modulus < 2**64:
            return flint.nmod_poly(list(value), ring.modulus)
        return flint.fmpz_mod_poly_ctx(self.context(ring))(entries)

    def terms(self, ring: Ring, terms: Sequence[tuple[Any, Value]]) -> Any:  # noqa: ANN401
        """A polynomial in several variables, over the rings for which python-flint has them."""
        if ring.polynomial:
            raise CannotAsk
        kind = {"ZZ": "fmpz", "QQ": "fmpq"}.get(ring.kind)
        kind = kind or ("nmod" if ring.modulus < 2**64 else "fmpz_mod")
        modulus = [ring.modulus] if ring.modulus else []
        make = getattr(flint, f"{kind}_mpoly_ctx").get
        context = make(VARIABLES[: ring.variables], *modulus, ORDERS[ring.order])
        # The same exponents may come twice after somebody has made them smaller.
        parts = [context.from_dict({exponents: self.number(ring, c)}) for exponents, c in terms]
        return sum(parts, context.from_dict({}))

    def matrix(self, ring: Ring, rows: Sequence[Sequence[Value]]) -> Any:  # noqa: ANN401
        """A matrix, over the rings for which python-flint has them."""
        if ring.polynomial or ring.is_polynomials:
            raise CannotAsk
        shape = len(rows), len(rows[0])
        entries = [self.number(ring, x) for row in rows for x in row]
        if ring.kind == "ZZ":
            return flint.fmpz_mat(*shape, entries)
        if ring.kind == "QQ":
            return flint.fmpq_mat(*shape, entries)
        if ring.modulus < 2**64:
            return flint.nmod_mat(*shape, entries, ring.modulus)
        return flint.fmpz_mod_mat(*shape, entries, self.context(ring))

    def plain(self, answer: Any) -> Any:  # noqa: ANN401
        """The answer as plain data."""
        if isinstance(answer, bool | int | str | float | Fraction):
            return answer
        if isinstance(answer, list | tuple):
            return [self.plain(x) for x in answer]
        if isinstance(answer, flint.fmpq):
            return Fraction(int(answer.p), int(answer.q))
        if isinstance(answer, flint.fq_default):
            numbers = [int(x) for x in answer.to_list()]
            return numbers[: max((i + 1 for i, x in enumerate(numbers) if x), default=0)]
        if hasattr(answer, "monoms"):
            terms = zip(answer.monoms(), answer.coeffs(), strict=True)
            return sorted([list(map(int, exponents)), self.plain(c)] for exponents, c in terms)
        if hasattr(answer, "coeffs"):
            return [self.plain(x) for x in answer.coeffs()]
        if hasattr(answer, "tolist"):
            return [self.plain(row) for row in answer.tolist()]
        return int(answer)


# The most coefficients of polynomials over GF(2^k) that PARI is asked about.
LONGEST_FOR_PARI = 30

# PARI prints its answers as lists of numbers, with fractions as texts, which is JSON. Two of its
# zeros need care: Mod(6, 8)^(2^64 + 1) is Mod(8, 8) in PARI 2.17.2, and a square of a polynomial in
# characteristic 2 has coefficients that are plain integers.
PREPARE = r"""
default(colors, "no"); default(parisizemax, "300M");
{plain(x) = my(t = type(x));
  if(t == "t_INT", x, t == "t_FRAC", Str(x), t == "t_INTMOD", lift(x) % x.mod,
     t == "t_FFELT", if(x == 0, [], apply(lift, Vecrev(x.pol))),
     t == "t_POL", if(x == 0, [], apply(plain, Vecrev(x * unit))),
     t == "t_MAT", vector(matsize(x)[1], i, vector(matsize(x)[2], j, plain(x[i, j]))),
     t == "t_VEC" || t == "t_COL", apply(plain, Vec(x)), error("no plain form for ", t))};
answer(f) = iferr(print([plain(f())]), E, print("\"", errname(E), "\""));
\\ Python rounds the quotient down, also for a negative divisor.
divide_down(a, b) = my(r = a % b); if(b < 0 && r, r += b); [(a - r) / b, r];
\\ PARI 2.17.2 needs more than 300 MB for some short polynomials over GF(p^2) with a large p. Then
\\ the determinant of Sylvester's matrix is asked for, which is the definition.
{resultant(a, b) = iferr(polresultant(a, b), E, matdet(polsylvestermatrix(a, b)),
  errname(E) == "e_STACK")};
\\ For a polynomial over a field, the multiple with leading coefficient 1.
monic(f) = f = Pol(f); if(f == 0, f, f / pollead(f));
\\ The echelon form where every pivot is 1 and alone in its column, and the number of pivots.
{echelon(m) = my([rows, columns] = matsize(m), r = 1);
  for(j = 1, columns,
    my(i = r); while(i <= rows && m[i, j] == 0, i++);
    if(i > rows, next);
    my(row = m[i, ] / m[i, j]); m[i, ] = m[r, ]; m[r, ] = row;
    for(k = 1, rows, if(k != r, m[k, ] -= m[k, j] * row));
    if(r++ > rows, break));
  [m, r - 1]};
\\ Over ZZ, the multiple whose leading coefficient is positive.
positive(f) = f = Pol(f); if(pollead(f) < 0, -f, f);
\\ The exponents and the coefficients of a polynomial in the variables of a list, lowest first.
{sparse(f, names) = if(f == 0, return([])); if(!#names, return([[[], f]])); my(out = List());
  for(e = 0, poldegree(f, names[1]),
    foreach(sparse(polcoef(f, e, names[1]), names[2..-1]), term,
      listput(out, [concat(e, term[1]), term[2]])));
  Vec(out)};
terms(f) = sparse(f * unit, names);
chosen(i) = names[i % #names + 1];
\\ The highest coefficient, by what the order of the terms compares.
{compared(e) = if(ordering == "lex", e, ordering == "grlex", concat(vecsum(e), e),
  concat(vecsum(e), -Vecrev(e)))};
{highest(f) = my(list = terms(f), best = list[1]);
  foreach(list, term, if(lex(compared(term[1]), compared(best[1])) > 0, best = term)); best[2]};
normal(f) = if(f == 0, f, n || unit != 1 || fractions, f / highest(f), highest(f) < 0, -f, f);
"""


def is_too_long_for_pari(ring: Ring, arguments: list[Argument]) -> bool:
    """Whether PARI could be wrong.

    Over GF(2^k), PARI 2.17.2 gives wrong remainders for about every tenth polynomial of degree 100
    or more. A remainder by a polynomial of degree 2 can have degree 204.
    """
    is_binary = ring.modulus == 2 and ring.polynomial
    return bool(is_binary) and any(
        kind == "poly" and len(value) > LONGEST_FOR_PARI for kind, value in arguments
    )


class Pari:
    """The program gp. It gets many questions at once, because starting it takes a while."""

    def number(self, ring: Ring, value: Any) -> str:  # noqa: ANN401
        """One number as PARI writes it."""
        if ring.is_polynomials:
            return self.make(ring._replace(is_polynomials=False), ("poly", value))
        if ring.polynomial:
            return f"subst(Polrev({list(value)}, 'z) * 'z^0, 'z, t)"
        return f"Mod({value}, n)" if ring.modulus else f"({value})"

    def make(self, ring: Ring, argument: Argument) -> str:
        """The text for one argument."""
        kind, value = argument
        if kind == "int":
            return str(value)
        if kind == "element":
            return self.number(ring, value)
        if kind == "numbers":
            return f"[{', '.join(self.number(ring, x) for x in value)}]"
        if kind == "terms":
            powers = (
                "*".join([self.number(ring, c), *map("{}^{}".format, VARIABLES, exponents)])
                for exponents, c in value
            )
            return f"({' + '.join(powers) or 0})"
        is_plain = not ring.polynomial and not ring.is_polynomials
        text = str if is_plain else lambda x: self.number(ring, x)
        if kind == "poly":
            return f"(Polrev([{', '.join(map(text, value))}]) * unit)"
        # Without Mat, a single row would be a vector.
        return f"(Mat([{'; '.join(', '.join(map(text, row)) for row in value)}]) * unit)"

    def question(self, ring: Ring, arguments: list[Argument], expression: str) -> str:
        """The lines that ask one question."""
        lines = [f"n = {ring.modulus};"]
        if ring.polynomial:
            lines.append(f"t = ffgen(Polrev({list(ring.polynomial)}, 'z) * Mod(1, n), 'z);")
        unit = "t^0" if ring.polynomial else "Mod(1, n)" if ring.modulus else "1"
        lines.append(f"unit = {unit};")
        # Times `one`, a plain number becomes an element of the ring.
        lines.append("one = unit * x^0;" if ring.is_polynomials else "one = unit;")
        if ring.variables:
            lines.append(f"names = [{', '.join(VARIABLES[: ring.variables])}];")
            lines.append(f'ordering = "{ring.order}"; fractions = {int(ring.kind == "QQ")};')
        lines += [f"{name} = {self.make(ring, argument)};"
                  for name, argument in zip("abcd", arguments, strict=False)]  # fmt: skip
        return "\n".join([*lines, f"answer(() -> {expression});"])

    def ask(self, questions: list[str]) -> list[Any]:
        """All the answers, as plain data, or "error" where there is none.

        It is None where the memory was not enough for PARI.
        """
        script = "\n".join([PREPARE, *questions])
        done = subprocess.run(["gp", "-q", "-f"], input=script, capture_output=True, text=True)
        answers = [json.loads(line) for line in done.stdout.splitlines() if line[:1] in '["']
        if len(answers) != len(questions):
            raise RuntimeError(f"PARI stopped early: {done.stdout[-500:]} {done.stderr[-500:]}")
        for question, answer in zip(questions, answers, strict=True):
            if isinstance(answer, str) and answer not in {*NO_ANSWER, "e_STACK"}:
                raise RuntimeError(f"PARI says {answer} to {question[:500]}")
        plain = {"e_STACK": None} | dict.fromkeys(NO_ANSWER, "error")
        return [plain[x] if isinstance(x, str) else with_fractions(x[0]) for x in answers]


def with_fractions(answer: Any) -> Any:  # noqa: ANN401
    """Turn the texts into fractions."""
    if isinstance(answer, list):
        return [with_fractions(x) for x in answer]
    return Fraction(answer) if isinstance(answer, str) else answer
