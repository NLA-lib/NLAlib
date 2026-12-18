/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.GolubKahan.Band.Certification
public import NLAlib.Krylov.GolubKahan.Band.Oracle
public import NLAlib.Krylov.Orthogonalization.CGS2.ExtendExact
public import NLAlib.Ops.Logic.RCLikeBlasReal
public import NLAlib.Ops.FiniteCertificate
public import NLAlib.Ops.Manifest
public import NLAlib.Ops.Profiles.BlasBatches

/-!
# Block Golub–Kahan with batched products and two classical passes

The certificate uses the full tree manifest with the caller's vector and batch prices.
The matrix is absent from the initial buffers.

## Main results

* `NLAlib.Krylov.GolubKahan.Band.Oracle.CGS2.run_checked`
  includes execution, output and resource guarantees.
-/

@[expose] public section

namespace NLAlib.Krylov.GolubKahan.Band.Oracle.CGS2

open Ops BlasBatches NLAlib.CGS2

/-- Expand only the basis extension. Preserve both directions of block products. -/
def table : Table Oracle.Operation Sampled CmpTst
  | .inl (.inl .extend) => .inl (cgs2ExtendRoutine 0).impl
  | .inl (.inr o) => .inr (Has.inj o)
  | .inr o => .inr (Has.inj o)

/-- The complete routine, with exact deflation at zero. -/
def routine (stream : ℕ) : Routine Sampled CmpTst := (solve stream).link table

/-- Zero and dependent columns are handled by the support-aware extension theorem. -/
theorem routine_meets {I : Interp Sampled CmpTst ℝ} {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} [ho : IsBatchedOracle I A]
    (hs : IsScalar RCLikeBlas.machine I) (hb : RCLikeBlas.IsExact I)
    (hc : IsCmp id I) (ht : IsSample I) (stream : ℕ) :
    (routine stream).Meets I (solveSpec stream id A) := by
  have : IsBatchedOracle (I.link table) A :=
    ⟨fun o => Interp.link_satisfies_kept rfl (ho.exact_call o)⟩
  have he := cgs2ExtendRoutine_meets_exact hs RCLikeBlas.exactModel_real
    hb.toExactBlas1 (fun _ => trivial) hc
  refine Routine.Meets.of_link (solve_meets (I := I.link table) ?_
    (fun s => Interp.link_satisfies_kept rfl (ht s)) stream)
  exact Interp.link_satisfies (T := table) (o := Has.inj OrthOp.extend) rfl
    (he.satisfies_ofRel (extendRoutine_implements _ _ _ _) fun _ _ _ _ => trivial)

private theorem extension_local (idx : List ℕ) :
    Count.oracleCost (stmtCost (cgs2Extend (Op := Sampled) (Tst := CmpTst) 0) idx) = 0 := by
  let localOp := fun o : Sampled => (Has.proj (G := BatchedOperatorOp) o).isNone
  have hs := Stmt.allOps_callsSatisfy localOp (fun o _ => localOp o = true)
    (fun _ ho _ => ho) (cgs2Extend (Op := Sampled) (Tst := CmpTst) 0) rfl idx
  unfold Count.oracleCost Count.lift
  rw [Finsupp.liftAddHom_apply]
  unfold Finsupp.sum
  refine Finset.sum_eq_zero fun k hk => ?_
  rcases k with ⟨(o | t), d⟩
  · have he := hs _ _ (Finsupp.mem_support_iff.mp hk)
    simp only [localOp, Option.isNone_iff_eq_none] at he
    simp [he]
  · simp

private theorem draw_local (s : ℕ) :
    Count.oracleCost (Count.one (Has.inj (SampleOp.draw s) : Sampled) [] (Tst := CmpTst)) = 0 :=
  Count.oracleCost_local _ _ rfl

/-- Each round still submits two blocks of width `b`. The initial extension and
both orthogonalization passes use only local kernels. -/
theorem routine_oracleCost (s m n b q u v g r t : ℕ) :
    Count.oracleCost (stmtCost (routine s).body [m, n, b, q, u, v, g, r, t]) =
      (2 * q, q * b, q * b) := by
  have extend : table (Has.inj OrthOp.extend) = .inl (cgs2ExtendRoutine 0).impl := rfl
  have draws : table (Has.inj (SampleOp.draw s)) = .inr (Has.inj (SampleOp.draw s)) := rfl
  have calls (o : BatchedOperatorOp) : table (Has.inj o) = .inr (Has.inj o) := rfl
  simp [routine, solve, routineWith, solveWith, stepWith, batch, sampleRoutine, sampleVector,
    Routine.link, Stmt.link, extend, draws, calls, cgs2ExtendRoutine, extendRoutine, Routine.impl,
    routineNF, stmtCost, useCost, Impl.Fits, extension_local, draw_local, map_sum,
    BatchedOperatorOp.cost, Nat.mul_comm q 2]

variable (p : Prices) (draw stream : ℕ)

/-- Reuse the abstract driver's five output blocks. -/
abbrev inputs := Certification.inputs.castOps (routine stream) rfl rfl

/-- Exact BLAS, ordinary samples, and the hidden rectangular matrix. -/
noncomputable def accessModel : AccessModel Sampled CmpTst (inputs stream).problem :=
  (model p (inputs stream).toInputs (fun _ A => A)).withSamples draw

instance confined : (accessModel p draw stream).Confined :=
  AccessModel.confined_withSamples _ (h := BlasBatches.confined p
    (inputs stream).toInputs (fun _ A => A)) draw

/-- The manifest includes both local passes of every extension. -/
noncomputable def algorithm :
    Algorithm (accessModel p draw stream) ((inputs stream).manifest (accessModel p draw stream)
      (fun _ A => solveSpec stream id A)) := by
  refine (inputs stream).algorithmOfMeets _ _ ?_ ?_
  · intro d _ x I h
    obtain ⟨ho, hs, hb, hc, ht⟩ := sampled_laws h
    have : IsBatchedOracle I x.val.1 := ho
    exact routine_meets hs hb hc ht stream
  · intro d _ x _ τ
    exact ⟨rfl, rfl, trivial, fun _ _ => ⟨trivial, trivial⟩⟩

/-- Only native batch calls see the matrix. -/
noncomputable def access : (inputs stream).Oracles (accessModel p draw stream) :=
  (oracles p (inputs stream).toInputs (fun _ A => A)).withSamples draw

/-- Total execution at every block size and iteration count. -/
theorem run_checked : (inputs stream).ExecutionGuarantees (algorithm p draw stream) :=
  (inputs stream).executionGuarantees _

end NLAlib.Krylov.GolubKahan.Band.Oracle.CGS2
