"""Native DGETRS with the actual row-swap source and an instrumented triangular solve."""
from ctypes import CDLL, POINTER, byref, c_char_p, c_double, c_int, c_size_t, cast, sizeof
from pathlib import Path
import subprocess
from math import isclose

from lu_differential import build_kernel

HERE = Path(__file__).parent


def build(compiler, source, helper, destination):
    subprocess.run([compiler, "-O0", "-fcheck=all", "-shared", "-fPIC", source, helper,
                    HERE / "solve_dependencies.f90", "-o", destination], cwd=destination.parent,
                   check=True)
    return CDLL(str(destination))


def exercise(lib, trans, n, r, lda, ldb, expected_info, singular=False, factor_lib=None):
    # A is obtained from L*U by undoing [2,3,3]. This order distinguishes Q and its inverse.
    packed = [[2, 1, 3], [2, 1, 4], [3, 2, 1]]
    original = [[6, 5, 18], [2, 1, 3], [4, 3, 10]]
    if factor_lib is not None:
        # A cycle pivot log is produced by this matrix during actual elimination.
        original = [[0, 0, 4], [4, 1, 1], [1, 4, 1]]
    if singular:
        packed[2][2] = 0
    p = (c_int * 7)(-11, -22, 2, 3, 3, -31, -37)
    a = (c_double * 23)(*range(23))
    b = (c_double * (4 + 6*max(1, r) + 3))(*range(4 + 6*max(1, r) + 3))
    def x(i, j):
        return j+2 if i == 0 else (i+1)*(1-j)
    if n > 0 and lda >= n:
        for i in range(n):
            for j in range(n):
                a[1+i+lda*j] = packed[i][j]
    positions = {}
    if n > 0 and r > 0 and ldb >= n:
        for i in range(n):
            for j in range(r):
                off = 4+i+j*ldb
                b[off] = sum((original[i][k] if trans.upper() == 'N' else original[k][i])*x(k,j)
                             for k in range(n))
                positions[off] = x(i,j)
    if factor_lib is not None:
        for i in range(n):
            for j in range(n):
                a[1+i+lda*j] = original[i][j]
        c_int.in_dll(factor_lib, "lu_event_count").value = 0
        status = c_int(-85)
        factor_lib.dgetf2_(byref(c_int(n)), byref(c_int(n)),
                           cast(byref(a, sizeof(c_double)), POINTER(c_double)), byref(c_int(lda)),
                           cast(byref(p, 2*sizeof(c_int)), POINTER(c_int)), byref(status))
        assert status.value == 0 and tuple(p[2:5]) == (2, 3, 3)
    old_a, old_p, old_b = bytes(a), bytes(p), list(b)
    count = c_int.in_dll(lib, 'solve_count')
    count.value = 0
    info = c_int(-85)
    args = [c_char_p(trans.encode()), byref(c_int(n)), byref(c_int(r)),
            cast(byref(a, sizeof(c_double)), POINTER(c_double)), byref(c_int(lda)),
            cast(byref(p, 2*sizeof(c_int)), POINTER(c_int)),
            cast(byref(b, 4*sizeof(c_double)), POINTER(c_double)), byref(c_int(ldb)), byref(info),
            c_size_t(1)]
    lib.dgetrs_(*args)
    event_array = ((c_int * 6)*8).in_dll(lib, 'solve_events')
    events = [tuple(v) for v in event_array[:count.value]]
    assert info.value == expected_info and bytes(a) == old_a and bytes(p) == old_p
    if expected_info:
        assert events == [(1,-expected_info,0,0,0,0)] and list(b) == old_b
    elif n == 0 or r == 0:
        assert not events and list(b) == old_b
    else:
        flags = [('L','N','U'), ('U','N','N')] if trans.upper() == 'N' else [('U','T','N'), ('L','T','U')]
        assert events == [(2,*map(ord,fs),n,r) for fs in flags]
        for k, val in enumerate(b):
            if k not in positions:
                assert val == old_b[k]
            elif not singular:
                assert isclose(val, positions[k], rel_tol=1e-13, abs_tol=1e-13), (trans,n,r,k,val,positions[k])
    return bytes(a), bytes(p), bytes(b), info.value, events


def compare_solve(compiler, source, generated, helper, emitted_helper, work, lu_source, lu_export):
    ref = build(compiler, source, helper, work / 'reference_solve.so')
    out = build(compiler, generated, emitted_helper, work / 'generated_solve.so')
    cases = [(t,3,r,5,6,0) for t,r in [('N',1),('N',3),('T',2),('C',3),('t',2),('n',33)]]
    cases += [('N',0,3,1,1,0),('T',3,0,4,4,0),('!',3,1,3,3,-1),
              ('N',-1,1,1,1,-2),('C',3,-1,3,3,-3),('N',3,0,2,3,-5),
              ('T',3,0,3,1,-8),('N',3,2,5,6,0,True)]
    for case in cases:
        assert exercise(ref,*case) == exercise(out,*case), case
    lu_ref = build_kernel(compiler, lu_source, work / "factor_for_ref.so")
    lu_generated = build_kernel(compiler, lu_export, work / "factor_for_generated.so")
    for mode in ("N", "T", "C"):
        args = (mode,3,2,5,6,0)
        assert exercise(ref,*args,factor_lib=lu_ref) == exercise(out,*args,factor_lib=lu_generated)
    return len(cases)+3
