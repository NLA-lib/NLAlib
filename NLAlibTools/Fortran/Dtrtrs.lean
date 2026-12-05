/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Basic

/-!
# Generated DTRTRS procedure

The fixed-form importer generated this syntax from the input source.

## Main results

* `dtrtrs` stores the parsed interface and executable statements.
-/

@[expose] public section

namespace NLAlib.Fortran

/-- Typed translation of the DTRTRS subroutine in the pilot Fortran subset. -/
def dtrtrs : Procedure where
  name := "DTRTRS"
  args := ["UPLO", "TRANS", "DIAG", "N", "NRHS", "A", "LDA", "B", "LDB", "INFO"]
  vars := [
    { name := "UPLO", ty := .character, access := .input },
    { name := "TRANS", ty := .character, access := .input },
    { name := "DIAG", ty := .character, access := .input },
    { name := "N", ty := .integer, access := .input },
    { name := "NRHS", ty := .integer, access := .input },
    { name := "A", ty := .double, shape := ["LDA", "*"], access := .input },
    { name := "LDA", ty := .integer, access := .input },
    { name := "B", ty := .double, shape := ["LDB", "*"], access := .inout },
    { name := "LDB", ty := .integer, access := .input },
    { name := "INFO", ty := .integer, access := .output },
    { name := "ZERO", ty := .double, value := some (.real "0.0D+0") },
    { name := "ONE", ty := .double, value := some (.real "1.0D+0") },
    { name := "NOUNIT", ty := .logical }]
  body :=
    .seq (.assign "INFO" (.int 0))
      (.seq (.assign "NOUNIT" (.app "LSAME" [.var "DIAG", .chr "N"]))
      (.seq (.branch (.app ".AND." [.app ".NOT." [.app "LSAME" [.var "UPLO", .chr "U"]],
          .app ".NOT." [.app "LSAME" [.var "UPLO", .chr "L"]]])
        (.assign "INFO" (.int (-1)))
        (.branch (.app ".AND." [.app ".AND." [.app ".NOT." [.app "LSAME" [.var "TRANS", .chr "N"]],
            .app ".NOT." [.app "LSAME" [.var "TRANS", .chr "T"]]],
            .app ".NOT." [.app "LSAME" [.var "TRANS", .chr "C"]]])
          (.assign "INFO" (.int (-2)))
          (.branch (.app ".AND." [.app ".NOT." [.var "NOUNIT"],
              .app ".NOT." [.app "LSAME" [.var "DIAG", .chr "U"]]])
            (.assign "INFO" (.int (-3)))
            (.branch (.app ".LT." [.var "N", .int 0])
              (.assign "INFO" (.int (-4)))
              (.branch (.app ".LT." [.var "NRHS", .int 0])
                (.assign "INFO" (.int (-5)))
                (.branch (.app ".LT." [.var "LDA", .app "MAX" [.int 1, .var "N"]])
                  (.assign "INFO" (.int (-7)))
                  (.branch (.app ".LT." [.var "LDB", .app "MAX" [.int 1, .var "N"]])
                    (.assign "INFO" (.int (-9)))
                    (.skip))))))))
      (.seq (.branch (.app ".NE." [.var "INFO", .int 0])
        (.seq (.invoke "XERBLA" [.chr "DTRTRS", .app "-" [.var "INFO"]])
          (.ret))
        (.skip))
      (.seq (.branch (.app ".EQ." [.var "N", .int 0])
        (.ret)
        (.skip))
      (.seq (.branch (.var "NOUNIT")
        (.count "INFO" (.var "N")
            (.branch (.app ".EQ." [.app "A" [.var "INFO", .var "INFO"], .var "ZERO"])
                (.ret)
                (.skip)))
        (.skip))
      (.seq (.assign "INFO" (.int 0))
      (.seq (.invoke "DTRSM" [.chr "Left", .var "UPLO", .var "TRANS", .var "DIAG", .var "N",
          .var "NRHS", .var "ONE", .var "A", .var "LDA", .var "B", .var "LDB"])
      (.ret))))))))

end NLAlib.Fortran
