"""Run pinned and exported DGETF2 with the same finite, positive-stride dependency backend."""

from ctypes import CDLL, POINTER, byref, c_double, c_int, cast, sizeof
from dataclasses import dataclass
import math
from pathlib import Path
import subprocess
import sys


@dataclass(frozen=True)
class Case:
    name: str
    m: int
    n: int
    lda: int
    rows: tuple = ()
    info: int = 0
    pivots: tuple = ()


def cases():
    tiny = sys.float_info.min
    return [
        Case("invalid M wins", -1, -1, 0, info=-1),
        Case("invalid N", 2, -1, 2, info=-2),
        Case("short LDA", 3, 0, 2, info=-4),
        Case("empty rows", 0, 3, 1),
        Case("empty columns", 3, 0, 4),
        Case("scalar", 1, 1, 1, ((-2,),), pivots=(1,)),
        Case("tall", 4, 2, 6, ((0,2), (2,1), (-4,2), (1,7))),
        Case("wide", 2, 4, 5, ((1,2,3,4), (3,5,7,11))),
        Case("first absolute tie", 3, 1, 4, ((1,), (-4,), (4,)), pivots=(2,)),
        Case("second iteration swaps packed multipliers", 3, 3, 6, ((8,2,3), (2,1,7), (4,7,9)), pivots=(1,3,3)),
        Case("zero first column continues", 3, 3, 5, ((0,1,0), (0,0,2), (0,4,1)), info=1, pivots=(1,3,3)),
        Case("singular middle", 3, 3, 4, ((4,0,2), (0,0,1), (2,0,7)), info=2),
        Case("all zero", 2, 3, 3, ((0,0,0), (0,0,0)), info=1, pivots=(1,2)),
        Case("small pivot divides", 2, 1, 4, ((tiny/16,), (tiny/32,)), pivots=(1,)),
        Case("threshold includes equality", 2, 1, 4, ((tiny,), (tiny/2,)), pivots=(1,)),
    ]


def build_kernel(compiler, source, object_file):
    deps = Path(__file__).with_name("lu_dependencies.f90")
    subprocess.run([compiler, "-shared", "-fPIC", "-std=f2008", "-pedantic-errors",
                    "-fcheck=all", "-ffp-contract=off", "-O0", source, deps, "-o", object_file],
                   cwd=object_file.parent, check=True)
    lib = CDLL(str(object_file))
    lib.dgetf2_.argtypes = [POINTER(c_int), POINTER(c_int), POINTER(c_double),
                           POINTER(c_int), POINTER(c_int), POINTER(c_int)]
    lib.dgetf2_.restype = None
    return lib


def exercise(lib, case):
    m, n, ld = case.m, case.n, case.lda
    offset, pivot_offset = 3, 2
    length = max(0, min(m, n)) if case.info >= 0 else 0
    a = (c_double * (offset + max(0, ld*n) + 4))()
    piv = (c_int * (pivot_offset + length + 2))()
    for i in range(len(a)):
        a[i] = 1000 + i
    for i in range(len(piv)):
        piv[i] = -777
    active = set()
    for i, row in enumerate(case.rows):
        for j, value in enumerate(row):
            index = offset + ld*j + i
            a[index] = value
            active.add(index)
    old = tuple(a)
    count = c_int.in_dll(lib, "lu_event_count")
    count.value = 0
    info = c_int(-777)
    lib.dgetf2_(byref(c_int(m)), byref(c_int(n)),
                cast(byref(a, offset*sizeof(c_double)), POINTER(c_double)), byref(c_int(ld)),
                cast(byref(piv, pivot_offset*sizeof(c_int)), POINTER(c_int)), byref(info))
    log = ((c_int * 6) * 64).in_dll(lib, "lu_events")
    events = tuple(tuple(event) for event in log[:count.value])
    assert info.value == case.info, (case.name, info.value)
    assert all(a[i] == old[i] for i in range(len(a)) if i not in active), case.name
    assert all(piv[i] == -777 for i in range(len(piv)) if not pivot_offset <= i < pivot_offset+length), case.name
    pivots = tuple(piv[pivot_offset:pivot_offset+length])
    if case.pivots:
        assert pivots == case.pivots, (case.name, pivots)
    if case.info < 0:
        assert events == ((1, -case.info, 0, 0, 0, 0),), (case.name, events)
    elif length == 0:
        assert not events, (case.name, events)
    else:
        assert events[0][:2] == (2, ord("S"))
        searches = [e for e in events if e[0] == 3]
        assert [(e[1], e[2], e[3]+j) for j, e in enumerate(searches)] == [
            (m-j, 1, pivots[j]) for j in range(length)], (case.name, events)
        qa = [list(row) for row in case.rows]
        for j, jp in enumerate(pivots):
            assert j+1 <= jp <= m
            qa[j], qa[jp-1] = qa[jp-1], qa[j]
        for i in range(m):
            for j in range(n):
                total = 0.0
                for k in range(length):
                    lik = 1 if i == k else a[offset+ld*k+i] if i > k else 0
                    ukj = a[offset+ld*j+k] if k <= j else 0
                    total += lik * ukj
                assert math.isclose(total, qa[i][j], rel_tol=1e-12, abs_tol=0.0) or (
                    qa[i][j] == 0 and abs(total) < 1e-12), (case.name, i, j, total, qa[i][j])
        if case.name in {"small pivot divides", "threshold includes equality"}:
            assert a[offset+1] == 0.5
            assert (5 in [event[0] for event in events]) == (case.name == "threshold includes equality")
    # Preserve bit-level output for the native comparison, including inactive storage.
    return bytes(a), bytes(piv), info.value, events


def compare_lu(compiler, original, generated, work):
    reference = build_kernel(compiler, original, work / "reference.so")
    exported = build_kernel(compiler, generated, work / "exported.so")
    examples = cases()
    for case in examples:
        expected = exercise(reference, case)
        actual = exercise(exported, case)
        if actual != expected:
            raise AssertionError(f"DGETF2 export disagrees for {case.name}")
    return len(examples)
