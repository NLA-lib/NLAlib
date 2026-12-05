"""Export both trial routines, re-import, kernel-check tree equality and compare compiled behavior."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from solve_differential import build as build_solve, compare_solve, exercise as exercise_solve
from swaps_differential import compare_swaps
from differential import run_trial
from lu_differential import build_kernel, cases, compare_lu, exercise


TOOLS = Path(__file__).resolve().parents[1]
ROOT = TOOLS.parents[1]


def command(args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, **kwargs)


def check_roundtrip(name, target, extra_import, work):
    source = work / f"{name.lower()}.f"
    command(["lake", "env", "lean", "--run", TOOLS / "export.lean", name, source])
    checked = equality_check(source, target, extra_import, work)
    command(["lake", "lean", checked])
    return source


def equality_check(source, target, extra_import, work):
    checked = work / f"{source.stem.title()}Reimport.lean"
    command([sys.executable, TOOLS / "import_fortran.py", source, "--lean", checked, "--decl", "reimported"])
    contents = checked.read_text()
    # Keep the re-imported definition intact and add its comparison to the original Lean value.
    contents = contents.replace("public import NLAlibTools.Fortran.Basic", f"public import {extra_import}")
    contents += f"\nnamespace NLAlib.Fortran\nexample : reimported.routine = {target} := rfl\nend NLAlib.Fortran\n"
    checked.write_text(contents)
    return checked


def reject_lost_return(source, work, compiler):
    # Remove only the RETURN inside the singular diagonal guard. Execution
    # then falls through to INFO = 0 and DTRSM. The reference is untouched.
    guard = "IF ( ( A ( INFO , INFO ) .EQ. ZERO ) ) THEN\n      RETURN"
    original = source.read_text()
    if original.count(guard) != 1:
        raise AssertionError("expected exactly one diagonal return in canonical export")
    mutant = work / "mutant.f"
    mutant.write_text(original.replace(guard, guard.replace("RETURN", "CONTINUE")))
    equality = equality_check(mutant, "dtrtrs.routine", "NLAlibTools.Fortran.Dtrtrs", work)
    result = subprocess.run(["lake", "lean", equality], cwd=ROOT, capture_output=True, text=True)
    diagnostic = result.stdout + result.stderr
    if result.returncode == 0 or "reimported.routine = dtrtrs.routine" not in diagnostic:
        raise AssertionError(f"expected a tree equality failure; Lean reported {diagnostic}")
    try:
        run_trial(compiler, mutant, work)
    except subprocess.CalledProcessError as err:
        # Case 3 has first zero at position 2. The mutant calls DTRSM and returns zero.
        if err.returncode == 4 and "3 0 1 0 0" in err.output:
            return
        raise
    raise AssertionError("compiled test missed the lost early return")


def reject_short_swap(source, work, compiler):
    call = "CALL DSWAP ( N ,"
    original = source.read_text()
    if original.count(call) != 1:
        raise AssertionError("expected DSWAP across all columns")
    mutant = work / "short_swap.f"
    mutant.write_text(original.replace(call, "CALL DSWAP ( 1 ,"))
    equality = equality_check(mutant, "dgetf2.routine", "NLAlibTools.Fortran.Dgetf2", work)
    result = subprocess.run(["lake", "lean", equality], cwd=ROOT, capture_output=True, text=True)
    if result.returncode == 0 or "reimported.routine = dgetf2.routine" not in result.stdout + result.stderr:
        raise AssertionError("re-import equality missed the changed DSWAP argument")
    lib = build_kernel(compiler, mutant, work / "short_swap.so")
    trial = next(case for case in cases() if case.name == "tall")
    try:
        exercise(lib, trial)
    except AssertionError as err:
        # The independently computed product after permutation must expose the short row swap.
        if len(err.args) == 1 and len(err.args[0]) == 5 and err.args[0][0] == trial.name:
            return
        raise
    raise AssertionError("LU reconstruction missed a row swap shortened to one column")


def reject_forward_undo(source, helper, work, compiler):
    # These two swaps do not commute. Undoing them in forward order permutes X incorrectly.
    old, new = "IPIV , ( -1 ) )", "IPIV , 1 )"
    text = source.read_text()
    if text.count(old) != 1:
        raise AssertionError("expected the negative DLASWP increment on the transpose path")
    mutant = work / "forward_undo.f"
    mutant.write_text(text.replace(old, new))
    target = equality_check(mutant, "dgetrs.routine", "NLAlibTools.Fortran.Dgetrs", work)
    result = subprocess.run(["lake", "lean", target], cwd=ROOT, capture_output=True, text=True)
    if result.returncode == 0 or "reimported.routine = dgetrs.routine" not in result.stdout + result.stderr:
        raise AssertionError("re-import equality missed the reversed pivot undo")
    lib = build_solve(compiler, mutant, helper, work / "forward_undo.so")
    try:
        exercise_solve(lib, "T", 3, 2, 5, 6, 0)
    except AssertionError as err:
        if len(err.args) == 1 and len(err.args[0]) == 6 and err.args[0][0] == "T":
            return
        raise
    raise AssertionError("transpose solve missed an incorrect undo order")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default=os.environ.get("FC", "gfortran"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        command(["lake", "env", "lean", "--run", TOOLS / "tests/export_errors.lean", work])
        for stem in ("signed", "bounds"):
            command([args.compiler, "-std=f2008", "-pedantic-errors", "-c", work / f"{stem}.f",
                     "-o", work / f"{stem}.o"])
        small = check_roundtrip("SIGNFLAG", "signFlag", "NLAlibTools.Fortran.Export", work)
        driver = work / "driver.f90"
        driver.write_text("""program signflag_driver
  implicit none
  integer :: n, info
  do n = -1, 1
    info = 77
    call signflag(n, info)
    if (info /= merge(-1, 1, n < 0)) stop 1
  end do
end program
""")
        program = work / "signflag"
        command([args.compiler, "-O0", "-fcheck=all", small, driver, "-o", program])
        command([program])
        regenerated = check_roundtrip("DTRTRS", "dtrtrs.routine", "NLAlibTools.Fortran.Dtrtrs", work)
        reference = run_trial(args.compiler, TOOLS / "fixtures/dtrtrs.f", work)
        actual = run_trial(args.compiler, regenerated, work)
        if actual != reference:
            raise SystemExit("DTRTRS traces differ after compiling the export")
        reject_lost_return(regenerated, work, args.compiler)
        print(actual.strip().splitlines()[-1])
        print("Lean and the compiled singular case both rejected deletion of the early return.")
        lu = check_roundtrip("DGETF2", "dgetf2.routine", "NLAlibTools.Fortran.Dgetf2", work)
        ncases = compare_lu(args.compiler, TOOLS / "fixtures/dgetf2.f", lu, work)
        print(f"Passed {ncases} DGETF2 cases, comparing packed storage, pivots, INFO and dependency traces.")
        reject_short_swap(lu, work, args.compiler)
        print("Lean equality and LU reconstruction both rejected a row swap shortened to one column.")
        swap = check_roundtrip("DLASWP", "dlaswp.routine", "NLAlibTools.Fortran.Dlaswp", work)
        swap_src = TOOLS / "fixtures/dlaswp.f"
        sw_cases = compare_swaps(args.compiler, swap_src, swap, work)
        print(f"Passed {sw_cases} DLASWP physical permutation cases.")
        solve = check_roundtrip("DGETRS", "dgetrs.routine", "NLAlibTools.Fortran.Dgetrs", work)
        sol_cases = compare_solve(args.compiler, TOOLS / "fixtures/dgetrs.f", solve, swap_src, swap, work,
                                  TOOLS / "fixtures/dgetf2.f", lu)
        print(f"Passed {sol_cases} DGETRS compiled solve cases.")
        reject_forward_undo(solve, swap, work, args.compiler)
        print("Lean equality and the compiled transpose solve both rejected an incorrect pivot undo.")
        print("Lean checked all five re-imported Ops routines by definitional equality.")
        for fixture in ("trsm_footprint.lean", "rounded_factor_solve.lean"):
            command(["lake", "env", "lean", "--run", TOOLS / "tests" / fixture])


if __name__ == "__main__":
    main()
