/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.GroupTheory.Perm.Basic

/-!
# Chronological row interchange logs

A new swap changes which current row will be read. Composition therefore places the new
swap before the previously computed map from current row to initial row.
-/

@[expose] public section
namespace NLAlib.Fortran.RowSwaps

/-- Permutation sending each final row index to its original index. -/
def order {ι : Type*} [DecidableEq ι] (pairs : List (ι × ι)) : Equiv.Perm ι :=
  pairs.foldl (fun σ p => (Equiv.swap p.1 p.2).trans σ) 1

end NLAlib.Fortran.RowSwaps
