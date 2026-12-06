"""Compile the pinned DGETRF2 panel calls and check their native BLAS arguments and output."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))
from import_panel import SOURCE, extract


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", default=os.environ.get("FC", "gfortran"))
    args = parser.parse_args()
    _, _, (first, last) = extract()
    calls = SOURCE.read_text().splitlines(keepends=True)[first - 1:last]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        panel = work / "panel.f"
        panel.write_text("""      SUBROUTINE PANEL( M, N1, N2, A, LDA )
      IMPLICIT NONE
      INTEGER M, N1, N2, LDA
      DOUBLE PRECISION A( LDA, * ), ONE
      PARAMETER ( ONE = 1.0D+0 )
      EXTERNAL DTRSM, DGEMM
""" + "".join(calls) + "      END\n")
        program = work / "panel_driver"
        subprocess.run([args.compiler, "-std=f2008", "-O0", "-fcheck=all", panel,
                        TOOLS / "tests/panel_driver.f90", "-o", program], cwd=work, check=True)
        subprocess.run([program], cwd=work, check=True)


if __name__ == "__main__":
    main()
