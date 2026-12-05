/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Basic

/-!
# Generated DGETF2 procedure

The fixed-form importer generated this syntax from the input source.

## Main results

* `dgetf2` stores the parsed interface and executable statements.
-/

@[expose] public section

namespace NLAlib.Fortran

/-- Typed translation of the DGETF2 subroutine in the pilot Fortran subset. -/
def dgetf2 : Procedure where
  name := "DGETF2"
  args := ["M", "N", "A", "LDA", "IPIV", "INFO"]
  vars := [
    { name := "M", ty := .integer, access := .input },
    { name := "N", ty := .integer, access := .input },
    { name := "A", ty := .double, shape := ["LDA", "*"], access := .inout },
    { name := "LDA", ty := .integer, access := .input },
    { name := "IPIV", ty := .integer, shape := ["*"], access := .inout },
    { name := "INFO", ty := .integer, access := .output },
    { name := "ONE", ty := .double, value := some (.real "1.0D+0") },
    { name := "ZERO", ty := .double, value := some (.real "0.0D+0") },
    { name := "SFMIN", ty := .double },
    { name := "I", ty := .integer },
    { name := "J", ty := .integer },
    { name := "JP", ty := .integer }]
  body :=
    .seq (.assign "INFO" (.int 0))
      (.seq (.branch (.app ".LT." [.var "M", .int 0])
        (.assign "INFO" (.int (-1)))
        (.branch (.app ".LT." [.var "N", .int 0])
          (.assign "INFO" (.int (-2)))
          (.branch (.app ".LT." [.var "LDA", .app "MAX" [.int 1, .var "M"]])
            (.assign "INFO" (.int (-4)))
            (.skip))))
      (.seq (.branch (.app ".NE." [.var "INFO", .int 0])
        (.seq (.invoke "XERBLA" [.chr "DGETF2", .app "-" [.var "INFO"]])
          (.ret))
        (.skip))
      (.seq (.branch (.app ".OR." [.app ".EQ." [.var "M", .int 0], .app ".EQ." [.var "N", .int 0]])
        (.ret)
        (.skip))
      (.seq (.assign "SFMIN" (.app "DLAMCH" [.chr "S"]))
      (.seq (.count "J" (.app "MIN" [.var "M", .var "N"])
        (.seq (.assign "JP" (.app "+" [.app "-" [.var "J", .int 1],
            .app "IDAMAX" [.app "+" [.app "-" [.var "M", .var "J"], .int 1], .app "A" [.var "J",
            .var "J"], .int 1]]))
          (.seq (.store "IPIV" [.var "J"] (.var "JP"))
          (.seq (.branch (.app ".NE." [.app "A" [.var "JP", .var "J"], .var "ZERO"])
            (.seq (.branch (.app ".NE." [.var "JP", .var "J"])
                (.invoke "DSWAP" [.var "N", .app "A" [.var "J", .int 1], .var "LDA",
                    .app "A" [.var "JP", .int 1], .var "LDA"])
                (.skip))
              (.branch (.app ".LT." [.var "J", .var "M"])
                (.branch (.app ".GE." [.app "ABS" [.app "A" [.var "J", .var "J"]], .var "SFMIN"])
                    (.invoke "DSCAL" [.app "-" [.var "M", .var "J"], .app "/" [.var "ONE",
                        .app "A" [.var "J", .var "J"]], .app "A" [.app "+" [.var "J", .int 1],
                        .var "J"], .int 1])
                    (.count "I" (.app "-" [.var "M", .var "J"])
                        (.store "A" [.app "+" [.var "J", .var "I"],
                            .var "J"] (.app "/" [.app "A" [.app "+" [.var "J", .var "I"],
                            .var "J"], .app "A" [.var "J", .var "J"]]))))
                (.skip)))
            (.branch (.app ".EQ." [.var "INFO", .int 0])
              (.assign "INFO" (.var "J"))
              (.skip)))
          (.branch (.app ".LT." [.var "J", .app "MIN" [.var "M", .var "N"]])
            (.invoke "DGER" [.app "-" [.var "M", .var "J"], .app "-" [.var "N", .var "J"],
                .app "-" [.var "ONE"], .app "A" [.app "+" [.var "J", .int 1], .var "J"], .int 1,
                .app "A" [.var "J", .app "+" [.var "J", .int 1]], .var "LDA",
                .app "A" [.app "+" [.var "J", .int 1], .app "+" [.var "J", .int 1]], .var "LDA"])
            (.skip))))))
      (.ret))))))

end NLAlib.Fortran
