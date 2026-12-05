/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Basic

/-!
# Generated DLASWP procedure

The fixed-form importer generated this syntax from the input source.

## Main results

* `dlaswp` stores the parsed interface and executable statements.
-/

@[expose] public section

namespace NLAlib.Fortran

/-- Typed translation of the DLASWP subroutine in the pilot Fortran subset. -/
def «dlaswp» : Procedure where
  name := "DLASWP"
  args := ["N", "A", "LDA", "K1", "K2", "IPIV", "INCX"]
  vars := [
    { name := "N", ty := .integer, access := .input },
    { name := "A", ty := .double, shape := ["LDA", "*"], access := .inout },
    { name := "LDA", ty := .integer, access := .input },
    { name := "K1", ty := .integer, access := .input },
    { name := "K2", ty := .integer, access := .input },
    { name := "IPIV", ty := .integer, shape := ["*"], access := .input },
    { name := "INCX", ty := .integer, access := .input },
    { name := "I", ty := .integer },
    { name := "I1", ty := .integer },
    { name := "I2", ty := .integer },
    { name := "INC", ty := .integer },
    { name := "IP", ty := .integer },
    { name := "IX", ty := .integer },
    { name := "IX0", ty := .integer },
    { name := "J", ty := .integer },
    { name := "K", ty := .integer },
    { name := "N32", ty := .integer },
    { name := "TEMP", ty := .double }]
  body :=
    .seq (.branch (.app ".GT." [.var "INCX", .int 0])
        (.seq (.assign "IX0" (.var "K1"))
          (.seq (.assign "I1" (.var "K1"))
          (.seq (.assign "I2" (.var "K2"))
          (.assign "INC" (.int 1)))))
        (.branch (.app ".LT." [.var "INCX", .int 0])
          (.seq (.assign "IX0" (.app "+" [.var "K1", .app "*" [.app "-" [.var "K1", .var "K2"],
              .var "INCX"]]))
            (.seq (.assign "I1" (.var "K2"))
            (.seq (.assign "I2" (.var "K1"))
            (.assign "INC" (.int (-1))))))
          (.ret)))
      (.seq (.assign "N32" (.app "*" [.app "/" [.var "N", .int 32], .int 32]))
      (.seq (.branch (.app ".NE." [.var "N32", .int 0])
        (.range "J" (.int 1) (.var "N32") (.int 32)
            (.seq (.assign "IX" (.var "IX0"))
              (.range "I" (.var "I1") (.var "I2") (.var "INC")
                (.seq (.assign "IP" (.app "IPIV" [.var "IX"]))
                  (.seq (.branch (.app ".NE." [.var "IP", .var "I"])
                    (.range "K" (.var "J") (.app "+" [.var "J", .int 31]) (.int 1)
                        (.seq (.assign "TEMP" (.app "A" [.var "I", .var "K"]))
                          (.seq (.store "A" [.var "I", .var "K"] (.app "A" [.var "IP", .var "K"]))
                          (.store "A" [.var "IP", .var "K"] (.var "TEMP")))))
                    (.skip))
                  (.assign "IX" (.app "+" [.var "IX", .var "INCX"])))))))
        (.skip))
      (.seq (.branch (.app ".NE." [.var "N32", .var "N"])
        (.seq (.assign "N32" (.app "+" [.var "N32", .int 1]))
          (.seq (.assign "IX" (.var "IX0"))
          (.range "I" (.var "I1") (.var "I2") (.var "INC")
            (.seq (.assign "IP" (.app "IPIV" [.var "IX"]))
              (.seq (.branch (.app ".NE." [.var "IP", .var "I"])
                (.range "K" (.var "N32") (.var "N") (.int 1)
                    (.seq (.assign "TEMP" (.app "A" [.var "I", .var "K"]))
                      (.seq (.store "A" [.var "I", .var "K"] (.app "A" [.var "IP", .var "K"]))
                      (.store "A" [.var "IP", .var "K"] (.var "TEMP")))))
                (.skip))
              (.assign "IX" (.app "+" [.var "IX", .var "INCX"])))))))
        (.skip))
      (.ret))))

end NLAlib.Fortran
