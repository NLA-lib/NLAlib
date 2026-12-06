/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Basic

/-!
# Recursive DGETRF2 panel fragment from Reference-LAPACK

The generator selects sibling call statements in the pinned DGETRF2 recursive branch.
The split precedes its first recursive factorization and row swaps. The two BLAS calls follow
those operations and precede the second recursive factorization.

## Main definitions

* `split` contains the two dimension assignments.
* `calls` contains the adjacent triangular solve and trailing update.
-/

@[expose] public section

namespace NLAlib.Fortran.Dgetrf2Panel

/-- Imported split dimensions of the recursive case. -/
def split : Code :=
  .seq (.assign "N1" (.app "/" [.app "MIN" [.var "M", .var "N"], .int 2]))
    (.assign "N2" (.app "-" [.var "N", .var "N1"]))

/-- Imported calls on source lines 239 through 245. -/
def calls : Code :=
  .seq (.invoke "DTRSM" [.chr "L", .chr "L", .chr "N", .chr "U", .var "N1", .var "N2", .var "ONE",
      .var "A", .var "LDA", .app "A" [.int 1, .app "+" [.var "N1", .int 1]], .var "LDA"])
    (.invoke "DGEMM" [.chr "N", .chr "N", .app "-" [.var "M", .var "N1"], .var "N2", .var "N1",
        .app "-" [.var "ONE"], .app "A" [.app "+" [.var "N1", .int 1], .int 1], .var "LDA",
        .app "A" [.int 1, .app "+" [.var "N1", .int 1]], .var "LDA", .var "ONE",
        .app "A" [.app "+" [.var "N1", .int 1], .app "+" [.var "N1", .int 1]], .var "LDA"])

end NLAlib.Fortran.Dgetrf2Panel
