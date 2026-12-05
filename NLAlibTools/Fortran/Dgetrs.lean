/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Basic

/-!
# Generated DGETRS procedure

The fixed-form importer generated this syntax from the input source.

## Main results

* `dgetrs` stores the parsed interface and executable statements.
-/

@[expose] public section

namespace NLAlib.Fortran

/-- Typed translation of the DGETRS subroutine in the pilot Fortran subset. -/
def «dgetrs» : Procedure where
  name := "DGETRS"
  args := ["TRANS", "N", "NRHS", "A", "LDA", "IPIV", "B", "LDB", "INFO"]
  vars := [
    { name := "TRANS", ty := .character, access := .input },
    { name := "N", ty := .integer, access := .input },
    { name := "NRHS", ty := .integer, access := .input },
    { name := "A", ty := .double, shape := ["LDA", "*"], access := .input },
    { name := "LDA", ty := .integer, access := .input },
    { name := "IPIV", ty := .integer, shape := ["*"], access := .input },
    { name := "B", ty := .double, shape := ["LDB", "*"], access := .inout },
    { name := "LDB", ty := .integer, access := .input },
    { name := "INFO", ty := .integer, access := .output },
    { name := "ONE", ty := .double, value := some (.real "1.0D+0") },
    { name := "NOTRAN", ty := .logical }]
  body :=
    .seq (.assign "INFO" (.int 0))
      (.seq (.assign "NOTRAN" (.app "LSAME" [.var "TRANS", .chr "N"]))
      (.seq (.branch (.app ".AND." [.app ".AND." [.app ".NOT." [.var "NOTRAN"],
          .app ".NOT." [.app "LSAME" [.var "TRANS", .chr "T"]]],
          .app ".NOT." [.app "LSAME" [.var "TRANS", .chr "C"]]])
        (.assign "INFO" (.int (-1)))
        (.branch (.app ".LT." [.var "N", .int 0])
          (.assign "INFO" (.int (-2)))
          (.branch (.app ".LT." [.var "NRHS", .int 0])
            (.assign "INFO" (.int (-3)))
            (.branch (.app ".LT." [.var "LDA", .app "MAX" [.int 1, .var "N"]])
              (.assign "INFO" (.int (-5)))
              (.branch (.app ".LT." [.var "LDB", .app "MAX" [.int 1, .var "N"]])
                (.assign "INFO" (.int (-8)))
                (.skip))))))
      (.seq (.branch (.app ".NE." [.var "INFO", .int 0])
        (.seq (.invoke "XERBLA" [.chr "DGETRS", .app "-" [.var "INFO"]])
          (.ret))
        (.skip))
      (.seq (.branch (.app ".OR." [.app ".EQ." [.var "N", .int 0], .app ".EQ." [.var "NRHS",
          .int 0]])
        (.ret)
        (.skip))
      (.seq (.branch (.var "NOTRAN")
        (.seq (.invoke "DLASWP" [.var "NRHS", .var "B", .var "LDB", .int 1, .var "N", .var "IPIV",
            .int 1])
          (.seq (.invoke "DTRSM" [.chr "Left", .chr "Lower", .chr "No transpose", .chr "Unit",
              .var "N", .var "NRHS", .var "ONE", .var "A", .var "LDA", .var "B", .var "LDB"])
          (.invoke "DTRSM" [.chr "Left", .chr "Upper", .chr "No transpose", .chr "Non-unit",
              .var "N", .var "NRHS", .var "ONE", .var "A", .var "LDA", .var "B", .var "LDB"])))
        (.seq (.invoke "DTRSM" [.chr "Left", .chr "Upper", .chr "Transpose", .chr "Non-unit",
            .var "N", .var "NRHS", .var "ONE", .var "A", .var "LDA", .var "B", .var "LDB"])
          (.seq (.invoke "DTRSM" [.chr "Left", .chr "Lower", .chr "Transpose", .chr "Unit",
              .var "N", .var "NRHS", .var "ONE", .var "A", .var "LDA", .var "B", .var "LDB"])
          (.invoke "DLASWP" [.var "NRHS", .var "B", .var "LDB", .int 1, .var "N", .var "IPIV",
              .int (-1)]))))
      (.ret))))))

end NLAlib.Fortran
