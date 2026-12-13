/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.AutomaticProgram
public import NLAlib.Eigensolvers.SpectralBisection.SolverWorkspace

/-!
# Peak memory of the full Frobenius-scaled bisection program

The staging buffers, schedule scratch and norm scratch have explicit cell counts. Only
one matrix or parameter operation uses private workspace at a time.

## Main results

* `NLAlib.SpectralBisection.AutomaticProfile.run_peak_le` bounds the peak resident
  memory of an execution from the five canonical input and output buffers.
-/

@[expose] public section
namespace NLAlib.SpectralBisection
open Ops

variable {Op Tst : Type}

private theorem normScratch [Has ScalarOp Op] (n : ℕ) (offs : List ℕ) :
    stmtPeak (fun (_ : Op) _ => 0) (Schur.frobNormStage (Q := Tst)) ([n] ++ offs) ≤
      2 * (n * n) := by
  apply stmtPeak_frame_le (d := [n, n])
  · simp [IExp.evalList, IExp.eval]
  intro os
  apply stmtPeak_frame_le (d := [2 * (n * n)])
  · simp [IExp.evalList, IExp.eval]
  intro es
  apply stmtPeak_frame_le (d := [2 * (n * n)])
  · simp [IExp.evalList, IExp.eval]
  intro fs
  simp only [nrm2SumRoutine, Routine.impl, routineNF, nrm2Sum, Stmt.alloc, Stmt.link]
  rw [stmtPeak]
  rw [stmtPeak_zero_of_allocationFree (by rfl)]
  simp [IExp.eval, StorageFormat.bytes_cell]

private theorem scheduleScratch [Has ParameterOp Op] [Has IndexOp Op] (n : ℕ) (os : List ℕ) :
    stmtPeak (fun (_ : Op) _ => 0) (automaticSchedule (Tst := Tst)) ([n] ++ os) ≤ 65 := by
  change 65 + stmtPeak _ _ _ ≤ 65
  rw [stmtPeak_zero_of_allocationFree (by rfl)]

variable [Has ParameterOp Op] [Has ScalarOp Op] [Has IndexOp Op] [Has MatrixOp Op]
    [Has SampleOp Op] [Has CmpTst Tst] [Has IdxTst Tst]

private theorem scratch_le (n a b : ℕ) (hn : 2 ≤ n) :
    stmtPeak (fun (_ : Op) _ => 0) (automaticBisectionProgram (Op := Op) (Tst := Tst)).body
      [n, a, b, 0, 0, 0, 0, 0] ≤
      2 * (n * n) + 7 +
        (6 * (n * n) * (n + a + 20) + 32 * (n * n) + 4 * n * (n + a + 20) +
          7 * n + 2 * (n + a + 20) + 24) := by
  let P := 6 * (n * n) * (n + a + 20) + 32 * (n * n) + 4 * n * (n + a + 20) +
    7 * n + 2 * (n + a + 20) + 24
  change _ ≤ 2 * (n * n) + 7 + P
  simp only [automaticBisectionProgram, stmtPeak_alloc]
  simp only [IExp.eval, List.getElem?_cons_zero, Option.getD_some]
  rw [show ∀ x : ℕ, 3 + (2 + (2 * (n * n) + (1 + (1 + x)))) = 2 * (n * n) + 7 + x by
    intro
    omega]
  apply Nat.add_le_add_left
  apply max_le
  · apply stmtPeak_frame_le (d := [n]) (by rfl)
    intro os
    exact (scheduleScratch n os).trans (by dsimp [P]; nlinarith)
  apply max_le
  · rw [stmtPeak_zero_of_allocationFree (by rfl)]
    omega
  apply max_le
  · apply stmtPeak_frame_le (d := [n]) (by rfl)
    intro os
    exact (normScratch n os).trans (by dsimp [P]; nlinarith)
  apply max_le
  · exact Nat.zero_le _
  apply max_le
  · rw [stmtPeak_zero_of_allocationFree (by rfl)]
    omega
  apply max_le
  · rw [stmtPeak_zero_of_allocationFree (by rfl)]
    omega
  apply Finset.sup_le
  intro L hL
  apply Finset.sup_le
  intro cap _
  apply max_le
  · apply stmtPeak_frame_le (d := [n, L, cap]) (by rfl)
    intro os
    apply (stmtPeak_solve_zero_le n L cap os hn).trans
    change L ∈ Finset.range (n + a + 20 + 1) at hL
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hL)
    dsimp [P]
    gcongr
  · rw [stmtPeak_zero_of_allocationFree (by rfl)]
    omega

/-- Private workspace price of one indexed operation or query in the dense profile. -/
def AutomaticProfile.callSpace (F : AutomaticProfile)
    (k : (AutomaticOp ⊕ (CmpTst ⊕ IdxTst)) × List ℕ) : ℕ :=
  match k.1 with
  | .inl o => F.resources.workspace o k.2
  | .inr _ => 0

/-- Maximum workspace price among all statically possible calls, at their actual shapes
in the automatic program for these input-format dimensions. -/
noncomputable def AutomaticProfile.workspaceEnvelope (F : AutomaticProfile) (n : ℕ) : ℕ :=
  let idx := (Program.environment (b := 5) (F.dims n)).idx
  (stmtCost automaticDenseProgram.body idx).support.sup (F.callSpace)

/-- Upper bound for total live cells. The profile admits at most $H=n + a + 20$ bisection
levels for order $n$ and accuracy exponent $a$. The maximum single active workspace
charge is added once. -/
theorem AutomaticProfile.run_peak_le (F : AutomaticProfile)
    {I : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ} {round : ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    {A : StoredMatrix round n} {δ : ℚ} {p : ℝ} {τ : Tape ℝ}
    {st : St (AutomaticOp ⊕ Bookkeeping) (CmpTst ⊕ IdxTst) ℝ}
    (h : F.run I round A δ p τ = some st) :
    let H := n + F.accuracyExponent + 20
    4 * (n * n) + n + 2 + st.peak ≤
      6 * (n * n) * H + 38 * (n * n) + 4 * n * H + 8 * n + 2 * H + 33 +
        F.workspaceEnvelope n := by
  obtain ⟨_, _, hp⟩ := F.run_resources h
  rw [automaticMemory_resident, staticPeak_eq,
    ResourceModel.queryReserve_of_zero _ (fun _ _ => rfl), Nat.add_zero] at hp
  let idx := (Program.environment (b := 5) (F.dims n)).idx
  have hW : (stmtCost automaticDenseProgram.body idx).BoundsWorkspace F.resources.workspace
      (F.workspaceEnvelope n) := by
    intro o ds used
    change F.callSpace (.inl o, ds) ≤ (stmtCost automaticDenseProgram.body idx).support.sup _
    exact Finset.le_sup (f := F.callSpace) (Finsupp.mem_support_iff.mpr used)
  have ht := stmtPeak_le_zero_add_on_support _ _ _ _ hW
  let : Has ScalarOp AutomaticOp := Has.sumLeft _ _ _ inferInstance
  let : Has IndexOp AutomaticOp := Has.sumLeft _ _ _ inferInstance
  let : Has SampleOp AutomaticOp := Has.sumLeft _ _ _ inferInstance
  let : Has MatrixOp AutomaticOp := Has.sumLeft _ _ _ inferInstance
  have hi : idx = [n, F.accuracyExponent, F.failureExponent, 0, 0, 0, 0, 0] := by
    simp [idx, Program.environment, AutomaticProfile.dims, List.ofFn_succ, Fin.succ]
  have hz := scratch_le (Op := AutomaticOp) (Tst := CmpTst ⊕ IdxTst) n
    F.accuracyExponent F.failureExponent hn
  change _ ≤ 4 * (n * n) + n + 2 + stmtPeak _ automaticDenseProgram.body idx at hp
  change stmtPeak (fun _ _ => 0) automaticDenseProgram.body _ ≤ _ at hz
  rw [← hi] at hz
  dsimp only
  omega

end NLAlib.SpectralBisection
