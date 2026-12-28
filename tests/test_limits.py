"""Long calls: they stop at a limit and on Ctrl-C, and other threads go on meanwhile."""

import random
import signal
import threading
import time

import pytest
from sorrel import GF, QQ, ZZ, LimitReached, Matrix, Zmod, symbols

# Nobody waits longer than this for a call that has to stop.
SOON = 1.0
PRIME = 2**61 - 1
DRAW = random.Random(1)


def number(bits):
    """An integer with this many binary digits."""
    return ZZ(DRAW.getrandbits(bits) | 1 << (bits - 1))


def poly(ring, degree, bits=60):
    """A polynomial with random coefficients."""
    return ring["x"]([DRAW.getrandbits(bits) for _ in range(degree)] + [1])


def square(ring, size, bits=60):
    """A square matrix with random entries."""
    return Matrix(ring, size, size, [DRAW.getrandbits(bits) for _ in range(size * size)])


def with_limits():
    """Calls that take a limit, and that need far longer than a second without one."""
    a, b = number(40_000_000), number(39_000_000)
    f, g = poly(GF(PRIME), 200_000), poly(GF(PRIME), 199_000)
    long = GF(2**521 - 1, check=False)
    # A matrix whose rank is one less than it could be, which takes more than one prime to prove.
    singular = square(ZZ, 400)[:, 1:] * square(ZZ, 400)[1:, :]
    c, d = (poly(ZZ, 600, 2000) * common for common in [poly(ZZ, 600, 2000)] * 2)
    power = sum(symbols("x:7")) ** 60
    product = poly(ZZ, 300, 200) * poly(ZZ, 300, 200)
    return {
        "integer-gcd": lambda **limits: a.gcd(b, **limits),
        "integer-lcm": lambda **limits: a.lcm(b, **limits),
        "integer-gcdex": lambda **limits: a.gcdex(b, **limits),
        "integer-root": lambda **limits: a.root(7, **limits),
        "poly-gcd": lambda **limits: f.gcd(g, **limits),
        "poly-gcdex": lambda **limits: f.gcdex(g, **limits),
        "poly-lcm": lambda **limits: f.lcm(g, **limits),
        "poly-resultant": lambda **limits: f.resultant(g, **limits),
        "poly-discriminant": lambda **limits: f.discriminant(**limits),
        "poly-values": lambda **limits: f.values(range(200_000), **limits),
        "poly-compose": lambda **limits: poly(ZZ, 300)(poly(ZZ, 300), **limits),
        "poly-irreducible": lambda **limits: poly(GF(PRIME), 3000).is_irreducible(**limits),
        "poly-factor": lambda **limits: poly(GF(PRIME), 3000).factor(**limits),
        "poly-factor-zz": lambda **limits: product.factor(**limits),
        "poly-roots": lambda **limits: poly(GF(PRIME), 20_000).roots(**limits),
        "poly-sqf": lambda **limits: poly(GF(PRIME), 200_000).sqf_list(**limits),
        "poly-gcd-zz": lambda **limits: c.gcd(d, **limits),
        "poly-gcdex-qq": lambda **limits: poly(QQ, 400).gcdex(poly(QQ, 399), **limits),
        "poly-gcd-long": lambda **limits: poly(long, 9000).gcd(poly(long, 8999), **limits),
        "poly-gcd-gf4": lambda **limits: poly(GF(4), 40_000).gcd(poly(GF(4), 39_999), **limits),
        "det-zz": lambda **limits: square(ZZ, 400).det(**limits),
        "det-long": lambda **limits: square(long, 250, 500).det(**limits),
        "inverse-qq": lambda **limits: square(QQ, 200).inv(**limits),
        "solve-zz": lambda **limits: square(ZZ, 400).solve(list(range(400)), **limits),
        "rank-zz": lambda **limits: singular.rank(**limits),
        "echelon-qq": lambda **limits: square(QQ, 300)[:-1, :].rref(**limits),
        "kernel-qq": lambda **limits: square(QQ, 300)[:-1, :].nullspace(**limits),
        "charpoly-zz": lambda **limits: square(ZZ, 150).charpoly(**limits),
        "adjugate-zmod": lambda **limits: square(Zmod(10**30), 90).adjugate(**limits),
        "expand": lambda **limits: power.expand(**limits),
    }


def without_limits():
    """Operators, which only Ctrl-C can stop."""
    f = poly(ZZ, 20_000, 3000)
    long = number(3_000_000)
    return {
        "integer-multiply": lambda: [number(200_000_000) * number(200_000_000)],
        "integer-divide": lambda: number(200_000_000) // number(100_000_000),
        "integer-power": lambda: ZZ(3) ** 10**9,
        "integer-power-mod": lambda: pow(ZZ(3), long, long),
        "integer-text": lambda: ZZ("7" * 30_000_000),
        "poly-multiply": lambda: f * f * f * f,
        "poly-power": lambda: f**9,
        "poly-divide": lambda: poly(QQ, 3000, 600) // poly(QQ, 1500, 600),
        "poly-power-mod": lambda: pow(poly(GF(PRIME), 5000), long, poly(GF(PRIME), 5001)),
        "field-power": lambda: GF(PRIME, 40).gen() ** long,
        "field-of-order": lambda: GF(PRIME, 300),
        "matrix-multiply": lambda: square(ZZ, 900, 900) * square(ZZ, 900, 900),
        "matrix-power": lambda: square(QQ, 40) ** 1000,
    }


def seconds_until_it_stops(call, error):
    """How long a call takes until it raises this error."""
    start = time.perf_counter()
    with pytest.raises(error):
        call()
    return time.perf_counter() - start


@pytest.mark.parametrize("name", with_limits())
def test_a_limit_on_time(name):
    call = with_limits()[name]
    assert seconds_until_it_stops(lambda: call(seconds=0.1), LimitReached) < 0.1 + SOON


@pytest.mark.parametrize("name", without_limits())
def test_ctrl_c(name):
    pressed = []

    def press():
        pressed.append(time.perf_counter())
        signal.raise_signal(signal.SIGINT)

    timer = threading.Timer(0.3, press)
    call = without_limits()[name]
    timer.start()
    seconds_until_it_stops(call, KeyboardInterrupt)
    assert time.perf_counter() - pressed[0] < SOON


def test_a_limit_on_memory():
    f, a = poly(GF(PRIME), 5000), square(ZZ, 30)
    for call, argument in [(f.gcd, poly(GF(PRIME), 4999)), (a.solve, list(range(30)))]:
        with pytest.raises(LimitReached, match="memory"):
            call(argument, megabytes=0.001)
        assert call(argument, megabytes=500) is not None


def test_other_threads_go_on():
    counted = [0]
    done = threading.Event()

    def count():
        while not done.is_set():
            counted[0] += 1
            time.sleep(0.001)

    thread = threading.Thread(target=count)
    matrix = square(ZZ, 400)
    thread.start()
    before = counted[0]
    with pytest.raises(LimitReached):
        matrix.det(seconds=0.3)
    during = counted[0] - before
    done.set()
    thread.join()
    assert during > 50


def test_limits_that_make_no_sense():
    a = square(ZZ, 3)
    assert a.det(seconds=None) == a.det(seconds=10, megabytes=10, threads=2) == a.det()
    for wrong in [{"minutes": 1}, {"seconds": "1"}]:
        with pytest.raises(TypeError):
            a.det(**wrong)
    with pytest.raises(ValueError, match="number of seconds"):
        a.det(seconds=-1)
