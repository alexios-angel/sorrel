"""Tests the GPU from Python. Without one, most of these are skipped, and the reason says so."""

import numpy
import pytest
import sorrel
from sorrel import GF, QQ, ZZ, Gpu, LimitReached, Matrix, Unsupported, Zmod

P = 1_073_741_789


@pytest.fixture(scope="module")
def gpu():
    try:
        return Gpu()
    except Unsupported as error:
        assert "GPU" in str(error) or "OpenCL" in str(error)
        pytest.skip(str(error))


def test_a_field_on_a_gpu_is_a_field(gpu):
    field = GF(7).on(gpu)
    assert gpu.name
    assert field.is_field and field.order() == 7
    assert repr(field) == "GF(7).on(Gpu())" and repr(field(3)) == "GF(7).on(Gpu())(3)"
    assert eval(repr(field), vars(sorrel).copy()) == field == field.on(gpu) != GF(7)
    assert field(3) / 5 == field(2) and hash(field) == hash(GF(7).on(gpu))


def test_values_of_other_rings_join_in(gpu):
    field = GF(7).on(gpu)
    a, b = Matrix(field, [[1, 2], [3, 4]]), Matrix(GF(7), [[5, 6], [0, 1]])
    assert (a * b).ring == (b * a).ring == (a * 3).ring == field
    assert GF(7)(field(3)) == 3 and (field(3) + GF(7)(5)).ring == field
    assert (field(3) + GF(7, 2).gen()).ring == GF(7, 2)
    assert field["x"] == GF(7)["x"]
    assert (GF(7)["x"].gen() + field(3)).ring == GF(7)["x"]
    assert a.charpoly() == Matrix(GF(7), [[1, 2], [3, 4]]).charpoly()


def test_large_matrices(gpu):
    rows = numpy.random.default_rng(1).integers(0, P, (700, 700))
    ours, theirs = Matrix(GF(P).on(gpu), rows), Matrix(GF(P), rows)
    assert GF(P)(ours.det()) == theirs.det()
    square = numpy.asarray(ours * ours)
    assert square.dtype == numpy.int64
    assert (square == numpy.asarray(theirs * theirs)).all()
    assert ours.inv() * ours == Matrix(GF(P).on(gpu), numpy.eye(700, dtype=int))
    # Copies for the GPU count too. Smaller matrices would stay on the processor, and need less.
    with pytest.raises(LimitReached):
        ours.inv(megabytes=1)


def test_what_a_gpu_can_not_do_is_refused(gpu):
    for ring in (ZZ, QQ, Zmod(7), GF(7)["x"], GF(7, 2), GF(1_073_741_827)):
        with pytest.raises(Unsupported, match="on a GPU"):
            ring.on(gpu)
