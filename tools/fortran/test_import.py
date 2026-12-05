"""Import coverage and refusal tests. Run using the interpreter with requirements.txt installed."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from import_fortran import DGETF2_SHA, DTRTRS_SHA, Unsupported, lean_module, parse_source, source_map, write_outputs


HERE = Path(__file__).resolve().parent
PINNED = HERE / "fixtures/dtrtrs.f"
MODULE = HERE.parents[1] / "NLAlibTools/Fortran/Dtrtrs.lean"
MANIFEST = HERE / "fixtures/dtrtrs.json"
SIGN = """      SUBROUTINE SIGNFLAG(N, INFO)
      INTEGER, INTENT(IN) :: N
      INTEGER, INTENT(OUT) :: INFO
      IF (N .LT. 0) THEN
         INFO = -1
      ELSE
         INFO = 1
      END IF
      END
"""


class ImportTests(unittest.TestCase):
    def test_regenerate_pinned_files(self):
        self.assertEqual(hashlib.sha256(PINNED.read_bytes()).hexdigest(), DTRTRS_SHA)
        with tempfile.TemporaryDirectory() as d:
            lean, manifest = (Path(d) / n for n in ("out.lean", "out.json"))
            subprocess.run([sys.executable, HERE / "import_fortran.py", PINNED,
                            "--lean", lean, "--manifest", manifest], check=True)
            self.assertEqual(lean.read_bytes(), MODULE.read_bytes())
            self.assertEqual(manifest.read_bytes(), MANIFEST.read_bytes())
        meta = json.loads(MANIFEST.read_text())
        self.assertEqual(set(meta["dependencies"]), {"MAX", "LSAME", "XERBLA", "DTRSM"})
        # The continued singular-diagonal test and its inline RETURN share a source span.
        code_map = meta["code_map"]
        self.assertTrue(any(r["node"] == "ret" and r["lines"] == [216, 217] for r in code_map))
        self.assertTrue(any(r["node"] == "invoke" and r["lines"] == [224, 225] for r in code_map))

    def test_regenerate_solver_and_helper(self):
        for stem in ("dgetrs", "dlaswp"):
            src = HERE / "fixtures" / (stem + ".f")
            with tempfile.TemporaryDirectory() as d:
                lean, manifest = (Path(d) / n for n in ("out.lean", "out.json"))
                subprocess.run([sys.executable, HERE / "import_fortran.py", src, "--lean", lean,
                                "--manifest", manifest], check=True)
                self.assertEqual(lean.read_bytes(), MODULE.with_name(stem.title()+".lean").read_bytes())
                self.assertEqual(manifest.read_bytes(), src.with_suffix(".json").read_bytes())
            meta = json.loads(src.with_suffix(".json").read_text())
            self.assertEqual(meta["upstream_path"], f"SRC/{stem}.f")
            if stem == "dgetrs":
                self.assertEqual(meta["dependencies"]["DLASWP"], "LAPACK helper")
                self.assertEqual(meta["dependencies"]["DTRSM"], "BLAS")

    def test_regenerate_lu(self):
        src = HERE / "fixtures/dgetf2.f"
        self.assertEqual(hashlib.sha256(src.read_bytes()).hexdigest(), DGETF2_SHA)
        with tempfile.TemporaryDirectory() as d:
            lean, manifest = (Path(d) / n for n in ("out.lean", "out.json"))
            subprocess.run([sys.executable, HERE / "import_fortran.py", src, "--lean", lean,
                            "--manifest", manifest], check=True)
            self.assertEqual(lean.read_bytes(), MODULE.with_name("Dgetf2.lean").read_bytes())
            self.assertEqual(manifest.read_bytes(), src.with_suffix(".json").read_bytes())
        data = json.loads(src.with_suffix(".json").read_text())
        self.assertEqual(set(data["dependencies"]),
                         {"DLAMCH", "IDAMAX", "DSCAL", "DGER", "DSWAP", "XERBLA", "ABS", "MAX", "MIN"})
        self.assertEqual(data["upstream_path"], "SRC/dgetf2.f")
        self.assertEqual(sum(entry["node"] == "store" for entry in data["code_map"]), 2)

    def test_lu_sequence_association_and_indexed_write_checks(self):
        src = (HERE / "fixtures/dgetf2.f").read_text()
        for old, new, error in [
            ("INTEGER            IDAMAX", "LOGICAL            IDAMAX", "external declaration IDAMAX"),
            ("A( J, J ), 1 )", "(A( J, J )), 1 )", "IDAMAX expects"),
            ("A( JP, 1 ), LDA )", "(A( JP, 1 )), LDA )", "signature mismatch"),
            ("IPIV( J ) = JP", "IPIV( J, J ) = JP", "invalid array reference"),
            ("IPIV( J ) = JP", "IPIV( J ) = ONE", "invalid indexed assignment"),
            ("INTEGER            IPIV( * )", "INTEGER, INTENT(IN) :: IPIV(*)", "write to INTENT(IN) IPIV"),
            ("DSCAL( M-J, ONE / A( J, J ), A( J+1, J ), 1 )", "DSCAL( M-J, ONE, ONE, 1 )", "signature mismatch"),
        ]:
            self.assertIn(old, src)
            with self.subTest(old=old), self.assertRaises(Unsupported) as err:
                parse_source(src.replace(old, new), "lu.f")
            self.assertIn(error, str(err.exception))

    def test_signed_branches_and_inferred_access(self):
        src = SIGN.lower().replace("integer, intent(in) ::", "integer").replace(
            "integer, intent(out) ::", "integer")
        _, (name, _, decls, _) = parse_source(src, "sign.f")
        self.assertEqual(name, "SIGNFLAG")
        self.assertEqual([(d.name, d.intent) for d in decls], [("N", "input"), ("INFO", "output")])

    def test_preserve_early_return_and_case_of_literals(self):
        text = PINNED.read_text()
        _, original = parse_source(text, PINNED)
        _, modified = parse_source(text.replace("     $         RETURN", "     $         CONTINUE"), PINNED)
        self.assertIn('.chr "Left"', lean_module("dtrtrs", original))
        self.assertNotEqual(original[3], modified[3])
        self.assertNotIn([216, 217], [r["lines"] for r in source_map(modified[3]) if r["node"] == "ret"])

    def test_structured_do_snapshot_syntax(self):
        src = """      SUBROUTINE SCAN(N,I)
      IMPLICIT NONE
      INTEGER N,I
      DO I=1,N
        N = 0
      END DO
      END
"""
        _, p = parse_source(src, "scan.f")
        self.assertEqual([d.intent for d in p[2]], ["inout", "output"])
        self.assertEqual(p[3].operands[0].tag, "count")

    def test_reject_out_of_profile_at_source(self):
        cases = [
            (SIGN.replace("INFO = -1", "STOP"), "sign.f:5-5: unsupported statement"),
            (SIGN.replace("INFO = -1", "CALL OTHER(N)"), "sign.f:5-5: unbound external"),
            (SIGN.replace("INFO = -1", "INFO = N ** 2"), "sign.f:5-5: unsupported expression"),
            (SIGN.replace("INFO = -1", "INFO = UNKNOWN"), "sign.f:5-5: unknown variable"),
            (SIGN.replace("INFO = -1", "N = -1"), "write to INTENT(IN)"),
            (SIGN.replace("INFO = -1", "INFO = INFO"), "uninitialized INTENT(OUT)"),
            (SIGN.replace("INTEGER, INTENT(IN)", "INTEGER(8), INTENT(IN)"), "unsupported type"),
            (SIGN.replace("INFO = -1", "DO INFO=2,N,0\n         END DO"), "DO increment must be nonzero"),
            ("!$OMP PARALLEL\n" + SIGN, "compiler directives"),
        ]
        for src, message in cases:
            with self.subTest(message=message), self.assertRaises(Unsupported) as err:
                parse_source(src, "sign.f")
            self.assertIn(message, str(err.exception))

    def test_binding_and_storage_boundaries(self):
        source = """      SUBROUTINE F(N,A,K)
      INTEGER N,K
      DOUBLE PRECISION A(N,*)
      IF (A(K,K) .EQ. A(N,N)) RETURN
      END
"""
        def before_end(line):
            return source.replace("      END", line + "\n      END")
        cases = [
            (before_end("      N = 1"), "leading dimension N must remain an input"),
            (before_end("      K = 2147483648"), "supported signed INTEGER range"),
            (before_end("      CALL XERBLA('F',K,K)"), "signature mismatch"),
            (source.replace("A(", "MAX(").replace("N,A,K", "N,MAX,K"), "shadows procedure or binding"),
            (source.replace("A(N,*)", "A(0:N,*)"), "unsupported array"),
            (source.replace("A(K,K)", "A(K)"), "invalid array reference"),
            (source.replace("A(K,K)", "A(1:K,K)"), "unsupported expression"),
            (source.replace("INTEGER N,K", "INTEGER N,K\n      EXTERNAL MAX"), "unbound External_Stmt"),
            (source.replace("INTEGER N,K", "INTEGER N,K\n      INTRINSIC COS"), "unbound Intrinsic_Stmt"),
            (source.replace("INTEGER N,K", "INTEGER N,K\n      INTEGER XERBLA"), "shadows procedure or binding"),
            (source.replace("INTEGER N,K", "INTEGER N,K\n      CHARACTER S")
             .replace("      IF ", "      S='LONG'\n      IF "), "CHARACTER assignment requires length one"),
            (before_end("      RETURN\n      PRINT *,K"), "unsupported statement"),
            (source + source, "expected exactly one SUBROUTINE"),
            (before_end("      GO TO 200\n  200 CONTINUE"), "unsupported statement"),
            (before_end("      DO 10 K=1,N\n   10 N=1"), "unsupported statement"),
        ]
        for src, message in cases:
            with self.subTest(message=message), self.assertRaises(Unsupported) as err:
                parse_source(src, "matrix.f")
            self.assertIn(message, str(err.exception))

    def test_call_and_machine_limits(self):
        source = PINNED.read_text()
        cases = [
            ("ONE = 1.0D+0", "ONE = 1D9999", "binary64 magnitude"),
            ("ONE = 1.0D+0", "ONE = 1D-9999", "binary64 magnitude"),
            ("LSAME( DIAG, 'N' )", "LSAME( DIAG, '' )", "nonempty character"),
            ("'Left', UPLO", "'', UPLO", "flags must be nonempty"),
            ("ONE, A, LDA, B,", "ONE, A, LDA, A,", "separate storage"),
        ]
        for old, new, reason in cases:
            with self.subTest(reason=reason), self.assertRaisesRegex(Unsupported, reason):
                parse_source(source.replace(old, new), "trial.f")

    def test_missing_or_mistyped_loop_label_never_drops_the_loop(self):
        src = PINNED.read_text().replace("   10    CONTINUE", "   20    CONTINUE")
        with self.assertRaisesRegex(Unsupported, "215: source line missing"):
            parse_source(src, "wrong-label.f")

    def test_lean_keyword_names(self):
        with tempfile.TemporaryDirectory() as d:
            src, out = Path(d) / "case.f", Path(d) / "out.lean"
            src.write_text(SIGN.replace("SIGNFLAG", "CASE"))
            for args, name in [([], "case"), (["--decl", "def"], "def")]:
                subprocess.run([sys.executable, HERE / "import_fortran.py", src, "--lean", out,
                                *args], check=True)
                self.assertIn(f"def «{name}» : Procedure where", out.read_text())

    def test_unwritable_manifest_preserves_lean_output(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "existing.lean"
            out.write_text("previous valid output")
            manifest = Path(d) / "missing-dir" / "manifest.json"
            result = subprocess.run([sys.executable, HERE / "import_fortran.py", PINNED, "--lean",
                                     out, "--manifest", manifest], capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(out.read_text(), "previous valid output")
            self.assertEqual(list(Path(d).iterdir()), [out])

    def test_second_replace_failure_restores_both_outputs(self):
        with tempfile.TemporaryDirectory() as d:
            out, metadata = Path(d) / "out.lean", Path(d) / "manifest.json"
            metadata.write_text("original manifest")
            replace_file = Path.replace
            def fail_at_manifest(staged, target):
                if target == metadata:
                    raise OSError("simulated manifest replace failure")
                return replace_file(staged, target)
            for existing in [False, True]:
                if existing:
                    out.write_text("original Lean")
                with patch.object(Path, "replace", fail_at_manifest), self.assertRaises(OSError):
                    write_outputs([(out, "new Lean"), (metadata, "new manifest")])
                self.assertEqual(out.exists(), existing)
                if existing:
                    self.assertEqual(out.read_text(), "original Lean")
                self.assertEqual(metadata.read_text(), "original manifest")

    def test_unsupported_cli_does_not_write_outputs(self):
        with tempfile.TemporaryDirectory() as d:
            src, out = Path(d) / "bad.f", Path(d) / "out.lean"
            src.write_text(SIGN.replace("INFO = -1", "STOP"))
            out.write_text("previous valid output")
            result = subprocess.run([sys.executable, HERE / "import_fortran.py", src, "--lean", out],
                                    text=True, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("bad.f:5-5", result.stderr)
            self.assertEqual(out.read_text(), "previous valid output")


if __name__ == "__main__":
    unittest.main()
