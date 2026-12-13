/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.OperationCount
public import NLAlib.Ops.Workspace

/-!
# Polynomial envelopes for stored workspace

Loop iterations reuse scratch. A loop contributes the bound for one iteration, evaluated
at the largest possible loop index. Sequential statements and alternatives use the sum
of their polynomial envelopes. The result bounds allocations before primitive scratch.

## Main results

* `NLAlib.Ops.stmtPeak_le_workspacePoly`
  bounds peak scratch storage by a polynomial in the input sizes.
-/

@[expose] public section

namespace NLAlib.Ops

variable {Op Tst : Type}

/-- A size polynomial bounding peak stored scratch of the source tree. -/
def Stmt.workspacePoly : Stmt Op Tst → List CountPoly → CountPoly
  | .skip, _ | .abort, _ | .call .., _ => []
  | .seq s t, env | .ite _ _ _ s t, env =>
      ((s.workspacePoly env).add (t.workspacePoly env)).normalize
  | .whileFuel n _ _ _ s t, env =>
      let e := env ++ [(n.upper env).normalize]
      ((s.workspacePoly e).add (t.workspacePoly e)).normalize
  | .loop n s, env | .bindIdx _ _ n s, env =>
      s.workspacePoly (env ++ [(n.upper env).normalize])
  | .allocAs fmt n s, env =>
      (((CountPoly.const fmt.bytes).mul (n.upper env)).add (s.workspacePoly env)).normalize
  | .frame ds args s, env =>
      s.workspacePoly (ds.map (fun e => (e.upper env).normalize) ++
        args.map (fun a => (a.off.upper env).normalize))
  | .note _ s, env => s.workspacePoly env

private theorem upper_getD {x idx : List ℕ} {env : List CountPoly}
    (h : BoundedBy x idx env) (n : IExp) :
    (n.eval idx).getD 0 ≤ CountPoly.eval x (n.upper env).normalize := by
  cases hv : n.eval idx with
  | none => exact Nat.zero_le _
  | some v => simpa using IExp.eval_le_upper h hv

private theorem append_round {x idx : List ℕ} {env : List CountPoly}
    (h : BoundedBy x idx env) (n : IExp) {i : ℕ} (hi : i ≤ (n.eval idx).getD 0) :
    BoundedBy x (idx ++ [i]) (env ++ [(n.upper env).normalize]) :=
  List.rel_append h (.cons (hi.trans (upper_getD h n)) .nil)

private theorem normalized_bounds {x vs : List ℕ} {ps : List CountPoly}
    (h : BoundedBy x vs ps) : BoundedBy x vs (ps.map CountPoly.normalize) := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (by simpa using hv) ih

/-- Stored scratch may be bounded without multiplying workspace by the number of iterations. -/
theorem stmtPeak_le_workspacePoly (s : Stmt Op Tst) {x idx : List ℕ}
    {env : List CountPoly} (h : BoundedBy x idx env) :
    stmtPeak (fun _ _ => 0) s idx ≤ CountPoly.eval x (s.workspacePoly env) := by
  induction s generalizing idx env with
  | skip => exact Nat.zero_le _
  | abort => exact Nat.zero_le _
  | call o ds ins outs => cases hd : IExp.evalList idx ds <;> simp [stmtPeak, hd]
  | seq s t ihs iht | ite _ _ _ s t ihs iht =>
    simp only [stmtPeak, Stmt.workspacePoly, CountPoly.eval_normalize, CountPoly.eval_add]
    exact max_le ((ihs h).trans (Nat.le_add_right ..)) ((iht h).trans (Nat.le_add_left ..))
  | allocAs fmt n s ih =>
    simp only [stmtPeak, Stmt.workspacePoly, CountPoly.eval_normalize, CountPoly.eval_add,
      CountPoly.eval_mul, CountPoly.eval_const]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by simpa using upper_getD h n)) (ih h)
  | loop n s ih =>
    exact Finset.sup_le fun i hi => ih (append_round h n (Finset.mem_range.mp hi).le)
  | bindIdx _ _ n s ih =>
    exact Finset.sup_le fun i hi =>
      ih (append_round h n (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  | whileFuel n _ _ _ s t ihs iht =>
    simp only [stmtPeak, Stmt.workspacePoly, CountPoly.eval_normalize, CountPoly.eval_add]
    exact max_le (Finset.sup_le fun i hi =>
      (ihs (append_round h n (Finset.mem_range.mp hi).le)).trans (Nat.le_add_right ..))
      (Finset.sup_le fun i hi =>
        (iht (append_round h n (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).trans
          (Nat.le_add_left ..))
  | frame ds args s ih =>
    simp only [stmtPeak, Stmt.workspacePoly]
    cases hd : IExp.evalList idx ds <;> cases ho : IExp.evalList idx (args.map Operand.off)
    all_goals try exact Nat.zero_le _
    refine ih ?_
    have h1 := normalized_bounds (IExp.evalList_le_upper h hd)
    have h2 := normalized_bounds (IExp.evalList_le_upper h ho)
    simpa only [List.map_map, Function.comp_def] using List.rel_append h1 h2
  | note _ _ ih => exact ih h

end NLAlib.Ops
