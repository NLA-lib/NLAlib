"""Compile and compare both DTRTRS programs against the same instrumented calls."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def run_trial(compiler, source, work):
    exe = work / "trial"
    driver = Path(__file__).resolve().with_name("dtrtrs_driver.f90")
    subprocess.run(
        [compiler, "-O0", "-fcheck=all", str(source.resolve()), str(driver), "-o", str(exe)],
        cwd=work, check=True,
    )
    return subprocess.check_output([exe], cwd=work, text=True, stderr=subprocess.STDOUT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("regenerated", type=Path)
    parser.add_argument("--compiler", default=os.environ.get("FC", "gfortran"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        reference = run_trial(args.compiler, args.original, Path(tmp))
        actual = run_trial(args.compiler, args.regenerated, Path(tmp))
    if reference != actual:
        raise SystemExit(f"Different traces:\nreference:\n{reference}\nregenerated:\n{actual}")
    print(actual.strip().splitlines()[-1], "Reference and export produced identical traces.")


if __name__ == "__main__":
    main()
