/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Ops.ExecutionAccess

/-!
# Recovering the checked launch of a certified execution

The resource bounds and the numerical postcondition refer to the same counted outcome.
Source admission is independent of the arithmetic execution.

## Main results

* `NLAlib.Ops.Program.exists_execBounded_of_execution` realizes a reference outcome with
  the finite executor, including its counts, scratch and tape position.
-/

@[expose] public section

namespace NLAlib.Ops

/-- An admitted execution whose memory and instruction counts fit the selected machine
limits returns precisely its reference state. -/
theorem Program.exists_execBounded_of_execution {Op Tst K : Type} {r b : ℕ}
    {p : Program Op Tst r b} {F : KernelMachine Op Tst K} {R : ResourceModel Op Tst}
    {formats : Fin b → StorageFormat} {L : KernelLimits} {τ : Tape K} {d : Fin r → ℕ}
    {m : Mem K} {st : Reference.State Op Tst K}
    (hr : Reference.Execution p (F.interp L.indexValues) R formats τ d m st)
    (ha : p.checkBounds F R formats L d m = .ok ())
    (hm : p.residentBytes formats m + st.peak ≤ L.payloadBytes)
    (hw : Count.lift (A := ℕ) (fun _ _ => 1) st.cost ≤ L.instructions) :
    ∃ out, p.execBounded F R formats L τ d m = .ok out ∧ out.toSt = st := by
  have he := (Reference.execution_iff_exec ..).mp hr
  rw [← Tools.map_toSt_execProgramC] at he
  obtain ⟨out, hex, rfl⟩ := Option.map_eq_some_iff.mp he
  have hlen : out.log.length = Count.lift (A := ℕ) (fun _ _ => 1) out.toSt.cost := by
    simpa [Tools.logWeight, Tools.CSt.toSt] using Tools.logWeight_eq (fun _ _ => 1) out.log
  have hh : out.log.length ≤ L.instructions := hlen ▸ hw
  exact ⟨out, by simp [execBounded, ha, hex, show p.residentBytes formats m + out.peak ≤
    L.payloadBytes from hm, hh, bind, Except.bind, pure, Except.pure], rfl⟩

/-- A counted loop whose rounds all charge the same number of instructions admits any
budget covering the full loop and returns exactly the unused instructions. -/
theorem Bounded.rounds_charge {step : ℕ → ℕ → Except KernelFault ℕ} {n i gas rate : ℕ}
    (h : ∀ j, i ≤ j → j < i + n → ∀ g, rate ≤ g → step j g = .ok (g - rate))
    (hf : n * rate ≤ gas) :
    Bounded.rounds step n i gas = .ok (gas - n * rate) := by
  induction n generalizing i gas with
  | zero => simp [Bounded.rounds]
  | succ n ih =>
    rw [Nat.succ_mul] at hf ⊢
    simp only [Bounded.rounds, h i le_rfl (by omega) gas (by omega), bind, Except.bind]
    rw [ih (fun j h₁ h₂ => h j (by omega) (by omega)) (by omega)]
    congr 1
    omega

end NLAlib.Ops
