"""Matrices, next to the plainest code that can compute with them, and arrays of NumPy."""

import random
from fractions import Fraction
from functools import reduce
from itertools import product
from math import prod

import numpy
import pytest
import sorrel
from sorrel import GF, QQ, ZZ, Matrix, Unsupported, Zmod

PRIME = 2**61 - 1
X = QQ["x"].gen()
SHAPES = [(1, 1), (2, 2), (3, 3), (5, 5), (2, 4), (4, 2), (1, 6), (0, 3), (3, 0)]


def multiply(a, b):
    """The product of two lists of rows."""
    columns = list(zip(*b, strict=True))
    return [[sum(x * y for x, y in zip(row, col, strict=True)) for col in columns] for row in a]


def determinant(rows):
    """The determinant by its first row."""
    if not rows:
        return 1
    smaller = ([row[:j] + row[j + 1 :] for row in rows[1:]] for j in range(len(rows)))
    terms = zip(rows[0], smaller, strict=True)
    return sum((-1) ** j * x * determinant(rest) for j, (x, rest) in enumerate(terms))


def one(n):
    """The rows of the matrix that changes nothing."""
    return [[int(i == j) for j in range(n)] for i in range(n)]


def kinds():
    """Rings, each with a function that gives a random entry."""
    small = lambda draw: draw.randint(-9, 9)  # noqa: E731
    long = lambda draw: draw.randint(-(10**30), 10**30)  # noqa: E731
    return [
        (ZZ, small),
        (ZZ, long),
        (QQ, lambda draw: QQ(small(draw), draw.randint(1, 9))),
        (GF(2), small),
        (GF(7), small),
        (GF(PRIME), long),
        (GF(2**127 - 1, check=False), long),
        (GF(2, 8), lambda draw: GF(2, 8)([draw.randint(0, 1) for _ in range(8)])),
        (GF(PRIME, 2), lambda draw: GF(PRIME, 2)([long(draw), long(draw)])),
        (Zmod(12), small),
        (Zmod(10**30), long),
        (QQ["x"], lambda draw: small(draw) * X + small(draw)),
    ]


def each_kind(function):
    """Runs a test for every kind of ring."""
    names = [f"{ring}-{i}" for i, (ring, _) in enumerate(kinds())]
    return pytest.mark.parametrize(("ring", "entry"), kinds(), ids=names)(function)


def some(ring, entry, shape, seed=0):
    """The rows of a random matrix, and the matrix."""
    draw = random.Random(str((seed, shape)))
    rows = [[ring(entry(draw)) for _ in range(shape[1])] for _ in range(shape[0])]
    return rows, Matrix(ring, *shape, [x for row in rows for x in row])


@each_kind
def test_operators(ring, entry):
    for shape in SHAPES:
        rows, a = some(ring, entry, shape, 1)
        others, b = some(ring, entry, shape, 2)
        assert (a.shape, a.rows, a.cols, len(a)) == (shape, *shape, prod(shape))
        assert a.tolist() == rows and list(a) == [x for row in rows for x in row]
        assert (a + b - b, a - b, -a, 2 * a) == (a, -(b - a), 0 * a - a, a + a)
        total = [
            [x + y for x, y in zip(r, s, strict=True)] for r, s in zip(rows, others, strict=True)
        ]
        assert (a + b).tolist() == total
        assert a.T.tolist() == [list(c) for c in zip(*rows, strict=True)] or 0 in shape
        assert a.T.T == a.transpose().T == a
        square = a * b.T
        assert square == a @ b.T and square.shape == (shape[0], shape[0])
        if 0 not in shape:
            assert square.tolist() == multiply(rows, [list(c) for c in zip(*others, strict=True)])


@each_kind
def test_determinants_and_what_follows_from_them(ring, entry):
    for n in range(6):
        rows, a = some(ring, entry, (n, n), 3)
        unit = Matrix(ring, n, n, [x for row in one(n) for x in row])
        determinants = a.det()
        assert determinants == determinant(rows)
        assert a * a.adjugate() == unit * determinants
        assert a.trace() == sum(rows[i][i] for i in range(n))
        assert a**0 == unit and a**3 == a * a * a
        # A matrix is a root of its own characteristic polynomial.
        f = a.charpoly("t")
        assert f.degree() == n
        is_several = ring == QQ["x"]
        f = [ring(f.coeff_wrt("t", i)) for i in range(n + 1)] if is_several else list(f)
        assert f[0] == (-1) ** n * determinants
        assert reduce(lambda total, c: total * a + c * unit, reversed(f), 0 * unit) == 0 * unit


@each_kind
def test_solving(ring, entry):
    if not (ring.is_field or ring == ZZ):
        return
    for shape in SHAPES[:-2]:
        rows, a = some(ring, entry, shape, 4)
        form, pivots = a.rref()
        assert len(pivots) == a.rank() == a.T.rank() <= min(shape)
        for i, j in enumerate(pivots):
            assert form.col(j).tolist() == [[int(k == i)] for k in range(shape[0])]
            assert not any(form.row(i).tolist()[0][:j])
        assert not any(x for i in range(len(pivots), shape[0]) for x in form.row(i))
        kernel = a.nullspace()
        assert len(kernel) == shape[1] - len(pivots)
        assert all(not any(a * x) and any(x) for x in kernel)
        # Every row is a sum of the rows of the form, with the factors that stand at the pivots.
        factors = Matrix([[row[j] for j in pivots] for row in rows]) if pivots else None
        assert factors is None or factors * form[: len(pivots), :] == a
        if shape[0] == shape[1] == len(pivots):
            assert a * a.inv() == a.inv() * a == a**0 and a**-2 == a.inv() ** 2
            b = some(ring, entry, (shape[0], 2), 5)[1]
            assert a * a.solve(b) == b
            assert a.solve([1] * shape[0]) == a.inv() * Matrix([1] * shape[0])


def test_what_has_no_answer():
    a, row = Matrix([[1, 2], [2, 4]]), Matrix([[1, 2]])
    for wrong in [a.inv, lambda: a**-1, lambda: a.solve([1, 1]), row.inv, row.det, row.charpoly,
                  lambda: a * row, lambda: a + row, lambda: Matrix([[1, 2], [3]]),
                  lambda: Matrix(2, 2, [1, 2, 3])]:  # fmt: skip
        with pytest.raises((ValueError, ZeroDivisionError)):
            wrong()
    with pytest.raises(ZeroDivisionError):
        a / 0
    for wrong in [lambda: a + 1, lambda: 1 / a, lambda: hash(a), lambda: Matrix("12"),
                  lambda: Matrix(3), lambda: a < a, lambda: a[0, 0, 0],
                  lambda: a["x"]]:  # fmt: skip
        with pytest.raises(TypeError):
            wrong()
    with pytest.raises(Unsupported, match="exponents above"):
        a**2**70
    with pytest.raises(ValueError, match="two variables x"):
        (a * X).charpoly()


def test_the_ring_is_the_smallest_one_with_all_entries():
    assert Matrix([[1, 2]]).ring == ZZ and Matrix([[1, QQ(1, 2)]]).ring == QQ
    assert Matrix([[1, Fraction(1, 2)], [X, 0]]).ring == QQ["x"]
    assert Matrix([[GF(7)(1), 9]]).ring == GF(7) and Matrix([]).ring == ZZ
    assert (Matrix([[1, 2]]) * QQ(1, 2)).ring == (Matrix([[1, 2]]) / 2).ring == QQ
    assert Matrix(QQ, [[1, 2]]) == Matrix([[1, 2]]) != Matrix([[1, 3]])
    assert (Matrix([[1, 2]]) == [[1, 2]], Matrix([[1, 2]]) == Matrix([[1], [2]])) == (False, False)
    with pytest.raises(ValueError, match="no common ring"):
        Matrix([[GF(7)(1), GF(5)(1)]])


def test_ways_to_write_a_matrix():
    a = Matrix([[1, 2], [3, 4], [5, 6]])
    assert a == Matrix(3, 2, [1, 2, 3, 4, 5, 6]) == Matrix(3, 2, lambda i, j: 2 * i + j + 1)
    assert a == Matrix(((1, 2), (3, 4), (5, 6))) == Matrix(a) == Matrix(ZZ, a.tolist())
    assert a == Matrix(range(2 * i + 1, 2 * i + 3) for i in range(3))
    assert Matrix([1, 2, 3]) == Matrix(3, 1, [1, 2, 3]) == Matrix([[1], [2], [3]])
    assert Matrix(GF(7), a)[2, 1] == 6 and Matrix(GF(5), a)[2, 0] == 0


@each_kind
def test_what_is_printed_can_be_pasted_back(ring, entry):
    names = {**vars(sorrel), "x": X}
    for shape in SHAPES:
        a = some(ring, entry, shape, 6)[1]
        again = eval(repr(a), names)
        assert again == a and again.ring == ring
    assert str(Matrix(QQ, [[QQ(1, 2), 3]])) == "Matrix([[1/2, 3]])"


def test_places():
    rows, a = some(ZZ, lambda draw: draw.randint(0, 99), (4, 5))
    table = numpy.array([[int(x) for x in row] for row in rows])
    indices = [1, -1, slice(None), slice(1, 3), slice(None, None, 2), slice(None, None, -1)]
    for i, j in product(indices, repeat=2):
        places = numpy.ix_(numpy.r_[:4][i].reshape(-1), numpy.r_[:5][j].reshape(-1))
        part = a[i, j] if isinstance(a[i, j], Matrix) else [[a[i, j]]]
        assert numpy.array_equal(numpy.asarray(part), table[places])
    assert (a[7], a[-1]) == (table[1, 2], table[3, 4])
    assert a.row(1) == a[1, :] and a.col(-1) == a[:, 4]
    assert a.row_join(a).shape == (4, 10) and a.col_join(a).shape == (8, 5)
    for wrong in [(4, 0), (0, 5), (-5, 0), 20, -21]:
        with pytest.raises(IndexError):
            a[wrong]


def test_changing_entries():
    a = Matrix([[1, 2], [3, 4]])
    same, before = a, a[:, :]
    copy = Matrix(a)
    a[0, 1] = 9
    assert same[0, 1] == 9 and before[0, 1] == copy[0, 1] == 2 and a.ring == ZZ
    a[1, 0] = QQ(1, 2)
    assert a == Matrix([[1, 9], [QQ(1, 2), 4]]) and a.ring == QQ and before.ring == ZZ
    a[:, 0] = [7, 8]
    a[0, :] = Matrix([[5, 6]])
    assert a == Matrix([[5, 6], [8, 4]])
    with pytest.raises(ValueError, match="no place"):
        before[0, 0] = GF(7)(1)
    with pytest.raises(ValueError, match="2 by 1 places"):
        a[:, 0] = [1, 2, 3]
    b = Matrix(GF(7), [[1, 2]])
    b[0, 0] = 10
    assert b[0, 0] == GF(7)(3) and b.ring == GF(7)


@pytest.mark.parametrize("name", ["int8", "uint8", "int16", "uint32", "int64", "uint64", "bool"])
def test_arrays_go_in_and_out(name):
    limits = (0, 1) if name == "bool" else (numpy.iinfo(name).min, numpy.iinfo(name).max)
    table = numpy.array([[limits[0], limits[1], 1], [0, 1, 0]], dtype=name)
    for array in [table, table.T, table[::-1, ::2], numpy.asfortranarray(table), table[:0]]:
        a = Matrix(array)
        assert a.shape == array.shape and a.tolist() == array.tolist()
        assert numpy.array_equal(numpy.asarray(a), array)
        assert Matrix(GF(7), array).tolist() == [[x % 7 for x in row] for row in array.tolist()]
    assert Matrix(table[0]).shape == (3, 1)


def test_types_of_arrays():
    small, long = Matrix([[1, -2]]), Matrix([[1, 2**63]])
    assert (numpy.asarray(small).dtype, numpy.asarray(long).dtype) == (numpy.int64, object)
    assert type(numpy.asarray(long)[0, 1]) is int
    assert numpy.asarray(Matrix(GF(PRIME), [[-1]])).tolist() == [[PRIME - 1]]
    assert numpy.asarray(Matrix([[QQ(1, 2)]]))[0, 0] == QQ(1, 2)
    assert numpy.asarray(Matrix([[QQ(1, 2)]]), dtype=float).tolist() == [[0.5]]
    assert Matrix(numpy.array([[Fraction(1, 2), 2**70]], dtype=object)).ring == QQ
    with pytest.raises(TypeError, match=r"float64.*astype"):
        Matrix(numpy.array([[0.5]]))
    with pytest.raises(ValueError, match="3 dimensions"):
        Matrix(numpy.zeros((2, 2, 2), dtype=int))


def test_arrays_leave_the_operators_to_us():
    array = numpy.array([[2**62, 1], [1, 1]])
    a = Matrix(array)
    for square in [a * array, array * a, a @ array, array @ a]:
        assert isinstance(square, Matrix) and square[0, 0] == 2**124 + 1
    assert array + a == a + array == 2 * a and (array - a) == 0 * a
    assert a * numpy.int64(3) == numpy.int64(3) * a == 3 * a
