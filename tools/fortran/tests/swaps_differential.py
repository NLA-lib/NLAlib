"""Check signed pivot strides, matrix offsets and strip boundaries in both DLASWP versions."""

import ctypes as C
import subprocess


def load(compiler, source, work, name):
    obj = work / f"swaps-{name}.so"
    subprocess.run([compiler, "-shared", "-fPIC", "-std=f2008", "-pedantic-errors",
                    "-fcheck=all", "-O0", source, "-o", obj], cwd=work, check=True)
    fn = C.CDLL(str(obj)).dlaswp_
    fn.argtypes = [C.POINTER(t) for t in [C.c_int, C.c_double, C.c_int, C.c_int,
                                          C.c_int, C.c_int, C.c_int]]
    fn.restype = None
    return fn


def exercise(fn, n, k1, k2, inc):
    ld, off_a, off_p = 9, 3, 2
    a = (C.c_double * (off_a + ld*n + 5))()
    for i in range(len(a)):
        a[i] = float(i + 1)
    before = list(a)
    expected = before[:]
    stride = abs(inc)
    piv = (C.c_int * (off_p + k1 + max(0, k2-k1)*stride + 3))()
    for i in range(len(piv)):
        piv[i] = -99
    for r in range(k1, k2+1):
        # First two non-self swaps share a row, exposing reversed execution.
        piv[off_p + k1 - 1 + (r-k1)*stride] = [4, 6, 6, 2, 5, 3][r-1]
    original_piv = bytes(piv)
    order = range(k1, k2+1) if inc > 0 else range(k2, k1-1, -1) if inc < 0 else []
    for r in order:
        target = piv[off_p + k1 - 1 + (r-k1)*stride]
        for j in range(n):
            i, p = off_a + j*ld + r-1, off_a + j*ld + target-1
            expected[i], expected[p] = expected[p], expected[i]
    fn(C.byref(C.c_int(n)), C.cast(C.byref(a, off_a*C.sizeof(C.c_double)), C.POINTER(C.c_double)),
       C.byref(C.c_int(ld)), C.byref(C.c_int(k1)), C.byref(C.c_int(k2)),
       C.cast(C.byref(piv, off_p*C.sizeof(C.c_int)), C.POINTER(C.c_int)), C.byref(C.c_int(inc)))
    assert list(a) == expected and bytes(piv) == original_piv, (n, k1, k2, inc)
    return bytes(a), bytes(piv)


def compare_swaps(compiler, original, generated, work):
    ref, emitted = load(compiler, original, work, "ref"), load(compiler, generated, work, "emitted")
    cases = [(n, 2, 5, inc) for n in [0, 1, 31, 32, 33, 64, 67] for inc in [-2, -1, 0, 1, 3]]
    cases += [(n, 4, 3, inc) for n in [1, 32] for inc in [-1, 1]]
    for args in cases:
        assert exercise(ref, *args) == exercise(emitted, *args)
    return len(cases)
