/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.OperationCount

/-!
# Pricing calls in the static instruction bound

A call can be budgeted by a dimension expression. Expanding its charge into unit calls
lets the same instruction-polynomial evaluator price scalar instructions and dense kernels.
This expansion is used in proofs only.

## Main results

`stmtWeightedCost_le_callCostTree` controls weighted work by the expanded tree.
-/

@[expose] public section

namespace NLAlib.Ops

/-- Replace each call by as many unit calls as its shape budget specifies. -/
def Stmt.callCostTree {Op Tst : Type} (price : Op → List IExp → IExp) :
    Stmt Op Tst → Stmt Op Tst
  | .skip => .skip
  | .abort => .abort
  | .call o ds _ _ => .loop (price o ds) (.call o [] [] [])
  | .seq s t => .seq (s.callCostTree price) (t.callCostTree price)
  | .ite q ds xs s t => .ite q ds xs (s.callCostTree price) (t.callCostTree price)
  | .whileFuel f q ds xs s t => .whileFuel f q ds xs (s.callCostTree price) (t.callCostTree price)
  | .bindIdx q xs b s => .bindIdx q xs b (s.callCostTree price)
  | .allocAs fmt n s => .allocAs fmt n (s.callCostTree price)
  | .loop n s => .loop n (s.callCostTree price)
  | .frame ds xs s => .frame ds xs (s.callCostTree price)
  | .note label s => .note label (s.callCostTree price)

/-- The weighted cost is bounded by the shape-priced tree whenever each call fits its
declared charge. Queries keep their original weights. -/
theorem stmtWeightedCost_le_callCostTree {Op Tst : Type} (op : Op → List ℕ → ℕ)
    (query : Tst → List ℕ → ℕ) (price : Op → List IExp → IExp)
    (hprice : ∀ o ds idx, ((IExp.evalList idx ds).map (op o)).getD 0 ≤
      ((price o ds).eval idx).getD 0) (s : Stmt Op Tst) (idx : List ℕ) :
    stmtWeightedCost op query s idx ≤
      stmtWeightedCost (fun _ _ => 1) query (s.callCostTree price) idx := by
  induction s generalizing idx with
  | skip | abort => exact le_rfl
  | call o ds _ _ =>
    simpa [Stmt.callCostTree, stmtWeightedCost, IExp.evalList] using hprice o ds idx
  | seq s t hs ht => exact Nat.add_le_add (hs _) (ht _)
  | ite q ds xs s t hs ht => exact Nat.add_le_add_left (max_le_max (hs _) (ht _)) _
  | allocAs _ _ s hs | note _ s hs => exact hs _
  | loop n s hs => exact Finset.sum_le_sum fun _ _ => hs _
  | bindIdx q xs b s hs =>
    exact Nat.add_le_add_left (Finset.sup_mono_fun fun _ _ => hs _) _
  | whileFuel f q ds xs s t hs ht =>
    exact Nat.add_le_add (Finset.sum_le_sum fun _ _ => Nat.add_le_add_left (hs _) _)
      (Finset.sup_mono_fun fun _ _ => ht _)
  | frame ds xs s hs =>
    simp only [stmtWeightedCost, Stmt.callCostTree]
    split <;> first | apply hs | exact le_rfl

end NLAlib.Ops
