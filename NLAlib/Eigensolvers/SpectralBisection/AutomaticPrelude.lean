/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.FrobeniusNormWord
public import NLAlib.Eigensolvers.SpectralBisection.AutomaticScheduleExecution
public import NLAlib.Eigensolvers.SpectralBisection.AutomaticTransforms

/-!
# Prelude of the automatic bisection program

## Main results

* `NLAlib.SpectralBisection.automaticPrelude_writes` relates the counted schedule,
  matrix load, norm pass and binary scale to the reference driver.
-/

@[expose] public section

namespace NLAlib.SpectralBisection

open Ops FrobeniusScaling

/-- Environment of the automatic program after the five scratch buffers are allocated. -/
def automaticFrame (n a b : ℕ) : Env :=
  ⟨[n, a, b, 0, 0, 0, 0, 0], List.range 10⟩

/-- The four instructions before the conditional dispatch of the automatic program,
with the actual caller offsets. -/
def automaticPrelude {O T : Type} [Has ParameterOp O] [Has IndexOp O] [Has ScalarOp O]
    (tail : Stmt O T) : Stmt O T :=
  (Stmt.frame [.var 0] [⟨1, .var 4⟩, ⟨2, .var 5⟩, ⟨5, .const 0⟩,
    ⟨6, .const 0⟩, ⟨6, .const 1⟩] automaticSchedule).seq
    ((Stmt.frame [.const 2 * (.var 0 * .var 0)] [⟨0, .var 3⟩, ⟨7, .const 0⟩]
      (unaryMap (Has.inj ScalarOp.copy))).seq
      ((Stmt.frame [.var 0] [⟨7, .const 0⟩, ⟨8, .const 0⟩] Schur.frobNormStage).seq
        ((Stmt.call (Has.inj (ParameterOp.unary .binaryScale)) []
          [⟨8, .const 0⟩] [⟨9, .const 0⟩]).seq tail)))

/-- The prelude runs to its continuation with the mathematical schedule, the stored
input and the canonical binary scale. It preserves all buffer lengths and the tape. -/
theorem automaticPrelude_writes {O T : Type} [Has ParameterOp O] [Has IndexOp O] [Has ScalarOp O]
    {I : Interp O T ℝ} {J : Interp DenseOp (CmpTst ⊕ IdxTst) ℝ} {M : Machine ℝ}
    {round : ℝ → ℝ} (hS : IsScalar M I) (hJ : IsScalar M J)
    (hC : ParameterContracts I round) (hD : IsDimensionCast M I)
    {τ : Tape ℝ} {n a b : ℕ} {δ p : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hexact : M.lit (n : ℚ) = n) {m : Mem ℝ}
    (hM : m.store.length = 10) (hA : HoldsMatrix (0, 0) A m.store)
    (hδ : m.store.get 1 0 = some δ) (hp : m.store.get 2 0 = some p)
    (hpar : 3 ≤ m.store.len 5) (hlim : 2 ≤ m.store.len 6)
    (hB : 2 * (n * n) ≤ m.store.len 7) (hz : 0 < m.store.len 8) (hs : 0 < m.store.len 9)
    {tail : Stmt O T} {P : Mem ℝ → Prop}
    (cont : ∀ t α, t.pos = m.pos → t.store.length = 10 →
      (∀ i, t.store.len i = m.store.len i) →
      (∀ z ∈ scheduleOutputs, t.store.cellFn z = some (scheduleWord n δ p round z)) →
      HoldsMatrix (7, 0) A t.store → t.store.get 9 0 = some α →
      scale J A = some α →
      Writes .total I τ tail (automaticFrame n a b) (Fp.above 3) P t) :
    Writes .total I τ (automaticPrelude tail) (automaticFrame n a b) (Fp.above 3) P m := by
  unfold automaticPrelude
  have hsc := automaticSchedule_writes (τ := τ) hC hD hexact hM hδ hp hpar hlim
  refine Writes.seq_le (hsc.in_frame rfl rfl ?_) ?_ ?_
  · simp [Mem.Live, hM]
  · intro x i hi
    simp only [Fp.cells, scheduleOutputs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h | h | h <;>
      have hx := congrArg Prod.fst h <;> change 3 ≤ x <;> omega
  · intro μ hμ ⟨hμp, hμs⟩
    have hAμ := hA.of_eqOff hμ (by
      intro x i hi hf
      rcases hf with ⟨rfl, -, -⟩
      simp [Fp.cells, scheduleOutputs] at hi)
    have rnd := unaryMap_writes_of_disj_or_eq (md := .total)
      (τ := τ) (m := μ) (x := (0, 0)) (y := (7, 0)) (f := id)
      (hS .copy) (.inl (Fp.disj_inBlock_of_ne (by decide)))
      hAμ (by simpa [hμ.len_eq] using hB)
    refine Writes.seq_le (rnd.in_frame rfl rfl ?_) ?_ ?_
    · simp [Mem.Live, hμ.length_eq, hM]
    · intro x i h
      rcases h with ⟨rfl, -, -⟩
      exact (by decide : 3 ≤ 7)
    · intro ν hν ⟨hνp, hνB⟩
      have hBν : HoldsMatrix (7, 0) A ν.store := by
        simpa [HoldsMatrix] using hνB
      have hnorm := frobNormStage_writes_scale (τ := τ) (m := ν) (z := (8, 0)) hS hJ
        (by simp [Mem.Live, hν.length_eq, hμ.length_eq, hM])
        hBν (by simpa [hν.len_eq, hμ.len_eq] using hz)
      refine Writes.seq_le (hnorm.in_frame rfl rfl
        (by simp [Mem.Live, hν.length_eq, hμ.length_eq, hM])) ?_ ?_
      · intro x i h
        rcases h with ⟨rfl, -, -⟩
        exact (by decide : 3 ≤ 8)
      · intro ω hω ⟨hωp, value, hv, hscale⟩
        have hpow := writes_call_un (md := .total) (τ := τ) (m := ω)
          (ρ := automaticFrame n a b) (ins := [⟨8, .const 0⟩]) (outs := [⟨9, .const 0⟩])
          (x := (8, 0)) (z := (9, 0)) (hC (.unary .binaryScale)) rfl rfl trivial hv
          (v := normScale value) rfl
          (by simpa [hω.len_eq, hν.len_eq, hμ.len_eq] using hs)
        refine Writes.seq_le hpow ?_ ?_
        · intro x i h
          rcases h with ⟨rfl, -, -⟩
          exact (by decide : 3 ≤ 9)
        · intro t ht ⟨htp, hts⟩
          have hp' := htp.trans (hωp.trans (hνp.trans hμp))
          have hlen := ht.length_eq.trans
            (hω.length_eq.trans (hν.length_eq.trans (hμ.length_eq.trans hM)))
          have hl j := (ht.len_eq j).trans
            ((hω.len_eq j).trans ((hν.len_eq j).trans (hμ.len_eq j)))
          have hpar' z (h : z ∈ scheduleOutputs) :
              t.store.cellFn z = some (scheduleWord n δ p round z) := by
            rcases z with ⟨x, i⟩
            have hx : x ∈ scheduleOutputs.map Prod.fst := List.mem_map.mpr ⟨(x, i), h, rfl⟩
            change x ∈ [5, 5, 5, 6, 6] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            change t.store.get x i = _
            rw [ht.get_eq (fun hm => by have := hm.1; omega),
              hω.get_eq (fun hm => by have := hm.1; omega),
              hν.get_eq (fun hm => by have := hm.1; omega)]
            exact hμs (x, i) h
          have hb' := (hBν.of_eqOff hω (Fp.disj_inBlock_of_ne (by decide))).of_eqOff ht
            (Fp.disj_inBlock_of_ne (by decide))
          exact cont t (normScale value) hp' hlen hl hpar' hb' hts hscale

/-- Capture the result of the caller after scratch deallocation. The statement body is
passed with its actual five allocation binders. -/
theorem automatic_allocs_writes {O T : Type} {I : Interp O T ℝ} {τ : Tape ℝ}
    {n a b : ℕ} {m : Mem ℝ}
    (hlen : m.store.length = 5) {body : Stmt O T}
    {out : Option (Matrix (Fin n) (Fin n) ℂ × (Fin n → ℝ))}
    (cont : ∀ s : Store ℝ, s.length = 10 →
      s.len 5 = 3 → s.len 6 = 2 → s.len 7 = 2 * (n * n) →
      s.len 8 = 1 → s.len 9 = 1 → Store.Below 5 m.store s →
      Writes .total I τ body (automaticFrame n a b) (Fp.above 3)
        (fun t => automaticResult n t = out) ⟨s, m.pos⟩) :
    Writes .total I τ
      (Stmt.allocs [.const 3, .const 2, .const 2 * (.var 0 * .var 0), .const 1, .const 1] body)
      (Program.environment (b := 5) (![n, a, b] : Fin 3 → ℕ))
      (Fp.above 3) (fun t => automaticResult n t = out) m := by
  apply writes_allocs_preserving_post
    (ns := [3, 2, 2 * (n * n), 1, 1]) rfl
  · intro s s' pos hbelow h
    unfold automaticResult at h ⊢
    have hq := hbelow.readBlock (b := 3) (by omega) 0 (2 * (n * n))
    have he := hbelow.readBlock (b := 4) (by omega) 0 n
    simpa only [← hq, ← he] using h
  · intro s hsize hs hbelow
    have hs0 : s.len 5 = 3 := by simpa [hlen] using hs 0 (by simp)
    have hs1 : s.len 6 = 2 := by simpa [hlen] using hs 1 (by simp)
    have hs2 : s.len 7 = 2 * (n * n) := by simpa [hlen] using hs 2 (by simp)
    have hs3 : s.len 8 = 1 := by simpa [hlen] using hs 3 (by simp)
    have hs4 : s.len 9 = 1 := by simpa [hlen] using hs 4 (by simp)
    have hg := cont s (by simpa [hlen] using hsize) hs0 hs1 hs2 hs3 hs4 (hlen ▸ hbelow)
    rw [hlen]
    exact hg.mono le_sup_left (fun _ _ h => h)

end NLAlib.SpectralBisection
