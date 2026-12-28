"""Primes, the factors of integers, and the functions of number theory."""

import itertools
import math
import random
from fractions import Fraction

import pytest
import sorrel
from sorrel import ZZ

# A prime of 343 bits, which no cheap proof reaches: p - 1 is twice two primes of 171 and 172 bits.
LONG_PRIME = 2 * (2**170 + 49) * (2**171 + 46229) + 1


def small_primes(below):
    """The primes below a number, found by dividing."""
    return [n for n in range(2, below) if all(n % d for d in range(2, n))]


def test_small_numbers_are_prime_when_nothing_divides_them():
    primes = small_primes(200)
    assert [n for n in range(-5, 200) if sorrel.isprime(n)] == primes
    assert list(sorrel.primerange(200)) == primes
    assert list(sorrel.primerange(100, 200)) == [p for p in primes if p >= 100]
    assert [sorrel.prime(i + 1) for i in range(len(primes))] == primes
    assert [sorrel.primepi(n) for n in range(10)] == [0, 0, 1, 2, 2, 3, 3, 4, 4, 4]


def test_the_primes_next_to_a_number():
    assert [sorrel.nextprime(n) for n in range(10, 15)] == [11, 13, 13, 17, 17]
    assert [sorrel.prevprime(n) for n in range(10, 15)] == [7, 7, 11, 11, 13]
    assert sorrel.nextprime(2, ith=2) == 5
    assert sorrel.nextprime(10**25) == 10**25 + 13
    assert sorrel.isprime(sorrel.randprime(1, 30))
    with pytest.raises(ValueError):
        sorrel.prevprime(2)


def test_factors_multiply_back_and_are_prime():
    draw = random.Random(3)
    for _ in range(20):
        n = draw.getrandbits(draw.choice([8, 32, 64, 90])) or 1
        product = 1
        for prime, exponent in sorrel.factorint(n).items():
            assert sorrel.isprime(prime), prime
            product *= prime**exponent
        assert product == n


def test_factors_of_the_numbers_at_the_edges():
    assert sorrel.factorint(0) == {0: 1}
    assert sorrel.factorint(1) == {}
    assert sorrel.factorint(-16) == {-1: 1, 2: 4}
    assert sorrel.factorint(24, multiple=True) == [2, 2, 2, 3]
    assert sorrel.factorint(10000000001, limit=200) == {101: 1, 99009901: 1}
    assert sorrel.primefactors(-5) == [5]
    assert sorrel.primefactors(10000000001, limit=300) == [101]
    assert ZZ(5040).factors() == {2: 4, 3: 2, 5: 1, 7: 1}
    # As in SymPy, factor is the one of formulas, also for one that comes out as a number.
    x = sorrel.symbols("x")
    assert (x**2 - 1).subs(x, 3).factor() == 8
    assert sorrel.factor(5040) == sorrel.sqf(5040) == 5040


def test_an_answer_that_is_only_probably_right_says_so():
    with pytest.raises(sorrel.Unsupported):
        sorrel.isprime(LONG_PRIME)
    answer = sorrel.isprime(LONG_PRIME, proof=False)
    assert answer.value is True
    assert str(LONG_PRIME) in answer.assumes
    with pytest.raises(TypeError):
        bool(answer)
    assert sorrel.factorint(3 * LONG_PRIME, proof=False).value == {3: 1, LONG_PRIME: 1}
    # 2^521 - 2 has enough small factors for a proof.
    assert sorrel.isprime(2**521 - 1) is True


def test_divisors_and_their_sums_against_the_definitions():
    for n in range(1, 60):
        divisors = [d for d in range(1, n + 1) if n % d == 0]
        coprime = [a for a in range(1, n + 1) if math.gcd(a, n) == 1]
        assert sorrel.divisors(n) == divisors
        assert sorrel.divisor_count(n) == len(divisors)
        assert sorrel.divisor_sigma(n) == sum(divisors)
        assert sorrel.divisor_sigma(n, 2) == sum(d * d for d in divisors)
        assert sorrel.totient(n) == len(coprime)


def test_square_roots_and_residues_against_a_search():
    for n in range(2, 40):
        squares = sorted({a * a % n for a in range(n)})
        assert sorrel.quadratic_residues(n) == squares
        for a in range(n):
            roots = [r for r in range(n) if r * r % n == a]
            assert sorrel.sqrt_mod(a, n, all_roots=True) == roots
            assert sorrel.is_quad_residue(a, n) == (a in squares)


def test_nth_roots_modulo_any_number_against_a_search():
    for n, degree in itertools.product(range(1, 50), [3, 4, 6]):
        for a in range(n):
            roots = [r for r in range(n) if pow(r, degree, n) == a]
            assert sorrel.nthroot_mod(a, degree, n, True) == roots, (a, degree, n)


def test_orders_and_logarithms_modulo_a_prime():
    assert sorrel.n_order(3, 7) == 6
    assert sorrel.primitive_root(19) == 2
    assert sorrel.primitive_root(21) is None
    for n in range(2, 200):
        root = sorrel.primitive_root(n, smallest=False)
        assert (root is None) == (sorrel.primitive_root(n) is None), n
        assert root is None or sorrel.is_primitive_root(root, n), n
    # The smallest root 5 of 40487 is no root modulo its square, so SymPy takes 5 + 40487 there.
    q = 40487
    assert sorrel.primitive_root(q**2) == 10
    assert sorrel.primitive_root(q**2, smallest=False) == 5 + q
    assert sorrel.primitive_root(2 * q**2, smallest=False) == 5 + q + q**2
    assert sorrel.is_primitive_root(3, 10)
    assert sorrel.discrete_log(41, 15, 7) == 3
    assert sorrel.nthroot_mod(11, 4, 19, True) == [8, 11]
    assert sorrel.jacobi_symbol(45, 77) == -1
    assert [sorrel.legendre_symbol(i, 7) for i in range(7)] == [0, 1, 1, -1, 1, -1, -1]


def test_congruences_and_continued_fractions():
    assert sorrel.crt([99, 97, 95], [49, 76, 65]) == (639985, 912285)
    assert sorrel.crt([12, 6, 17], [3, 4, 2]) is None
    assert sorrel.solve_congruence((2, 3), (3, 5), (2, 7)) == (23, 105)
    assert sorrel.continued_fraction(Fraction(3, 8)) == [0, 2, 1, 2]
    assert sorrel.continued_fraction_periodic(3, 2, 7) == [2, [1, 4, 1, 1]]
    convergents = sorrel.continued_fraction_convergents([0, 2, 1, 2])
    assert list(convergents) == [0, Fraction(1, 2), Fraction(1, 3), Fraction(3, 8)]


def test_continued_fractions_of_numbers_with_a_root():
    sqrt = sorrel.sqrt
    for x, (p, q, d, s) in {
        sqrt(7): (0, 1, 7, 1),
        (1 + 2 * sqrt(3)) / 5: (1, 5, 3, 2),
        Fraction(1, 6) - 3 * sqrt(5) / 4: (2, 12, 5, -9),
        (1 - sqrt(2)) ** 2: (3, 1, 2, -2),
        -sqrt(12) / 7: (0, 7, 3, -2),
    }.items():
        terms = sorrel.continued_fraction(x)
        assert terms == sorrel.continued_fraction_periodic(p, q, d, s), x
        first = list(itertools.islice(sorrel.continued_fraction_iterator(x), 20))
        repeated = itertools.chain(terms[:-1], itertools.cycle(terms[-1]))
        assert first == list(itertools.islice(repeated, 20)), x
        *_, last = itertools.islice(sorrel.continued_fraction_convergents(terms), 20)
        assert math.isclose(last, (p + s * math.sqrt(d)) / q), x
    for x in [sorrel.pi, sqrt(2) + sqrt(3), sqrt(-2), sqrt(sorrel.Symbol("x"))]:
        with pytest.raises(sorrel.Unsupported, match="the continued fraction of"):
            sorrel.continued_fraction(x)


def test_convergents_take_any_terms():
    terms = [1, Fraction(1, 2), -7, Fraction(1, 4)]
    found = sorrel.continued_fraction_convergents(iter(terms))
    assert list(found) == [1, 3, Fraction(19, 5), 7]
    assert list(sorrel.continued_fraction_convergents([])) == []
    with pytest.raises(ZeroDivisionError):
        list(sorrel.continued_fraction_convergents([1, 0]))


def test_egyptian_fractions_by_every_method():
    known = {
        "Greedy": [3, 11, 231],
        "Graham Jewett": [7, 8, 9, 56, 57, 72, 3192],
        "Takenouchi": [4, 7, 28],
        "Golomb": [3, 15, 35],
    }
    for algorithm, parts in known.items():
        assert sorrel.egyptian_fraction(Fraction(3, 7), algorithm) == parts
        assert sum(Fraction(1, part) for part in parts) == Fraction(3, 7)
    with pytest.raises(ValueError, match="no algorithm"):
        sorrel.egyptian_fraction(Fraction(3, 7), "Ahmes")


def test_the_other_numbers_of_number_theory():
    assert sorrel.mobius(13 * 7) == 1
    assert sorrel.reduced_totient(8) == 2
    assert sorrel.perfect_power(16) == (2, 4)
    assert sorrel.perfect_power(16, big=False) == (4, 2)
    assert sorrel.perfect_power(5) is False
    assert sorrel.perfect_power(Fraction(-27, 8)) == (Fraction(-3, 2), 3)
    assert sorrel.perfect_power(Fraction(1, 16), big=False) == (Fraction(1, 4), 2)
    assert sorrel.perfect_power(Fraction(4, 27)) is False
    assert sorrel.multiplicity(3, Fraction(1, 9)) == -2
    assert [sorrel.multiplicity(5, n) for n in [8, 5, 25, 125, 250]] == [0, 1, 2, 3, 3]
    assert sorrel.multiplicity_in_factorial(10, 25) == 6
    huge = sorrel.factorial(2**100, evaluate=False)
    assert sorrel.multiplicity(math.factorial(25), huge) == 52818775009509558395695966887
    assert sorrel.multiplicity(7, sorrel.factorial(30, evaluate=False)) == 4
    assert sorrel.mod_inverse(Fraction(2, 7), Fraction(5, 2)) == Fraction(7, 2)
    assert sorrel.npartitions(25) == 1958
    assert (sorrel.primorial(4), sorrel.primorial(4, nth=False)) == (210, 6)
    assert sorrel.primorial(sorrel.sqrt(101), nth=False) == 210
    assert (sorrel.primepi(Fraction(15, 2)), sorrel.primepi(-sorrel.sqrt(5))) == (4, 0)
    assert list(sorrel.divisors(12, generator=True, proper=True)) == [1, 2, 4, 3, 6]
    assert (sorrel.igcd(5, 10, 15), sorrel.ilcm(5, 10, 15)) == (5, 30)
    assert sorrel.integer_nthroot(26, 2) == (5, False)


def test_what_sorrel_lacks_is_refused_by_name():
    n = sorrel.Symbol("n", integer=True)
    with pytest.raises(sorrel.Unsupported, match=r"a formula .*: 4\*n"):
        sorrel.mobius(4 * n)
    with pytest.raises(sorrel.Unsupported, match="the whole part of pi"):
        sorrel.primepi(sorrel.pi)
    with pytest.raises(sorrel.Unsupported, match="visual=True"):
        sorrel.factorint(12, visual=True)
    with pytest.raises(sorrel.Unsupported, match="check=False"):
        sorrel.crt([12, 6, 17], [3, 4, 2], check=False)
    with pytest.raises(TypeError, match="rounded number"):
        sorrel.isprime(7.0)  # ty: ignore[invalid-argument-type]
