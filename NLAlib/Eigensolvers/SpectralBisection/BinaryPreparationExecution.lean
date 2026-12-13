/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinaryDriverExecution
public import NLAlib.Eigensolvers.SpectralBisection.BinaryScheduleExecution

/-!
# Preparing the normalized input to binary bisection

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.prepare_eval`
  connects the schedule, word exponents, component loops and
  norm stage to the exact memory passed to the bounded solver.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

/-- The normalized matrix and the intermediate finite scaling words. Each condition represents
a scalar computation or one of the individual component scale operations. -/
structure MatrixPreparation {K : Type} (F : WordFormat K) (N : ℕ) (x : ℕ → K) (peak : K) where
  /-- Binary exponent of the largest component. -/
  leading : K
  /-- Component vector passed to the Frobenius norm computation. -/
  first : ℕ → K
  /-- Computed norm of the first component vector. -/
  norm : K
  /-- Norm exponent plus two. -/
  correction : K
  /-- Combined scaling exponent retained by the output pass. -/
  exponent : K
  /-- Components passed to the normalized eigensolver. -/
  normalized : ℕ → K
  /-- Exact finite exponent extraction. -/
  leading_eq : binaryPrimitive F .exponent [peak] = some leading
  /-- First pass on the original words. -/
  first_eq : ∀ i < N, signedScaleWord F (x i) (F.neg leading) = some (first i)
  /-- The norm correction uses the same checked word sequence as the implementation. -/
  correction_eq : upperWord F norm = some correction
  /-- The final exponent is a checked sum. -/
  exponent_eq : basicWord F .add [leading, correction] = some exponent
  /-- The original words are scaled directly to the chosen unit-radius coordinates. -/
  normalized_eq : ∀ i < N, signedScaleWord F (x i) (F.neg exponent) = some (normalized i)

/-- Scratch state after preparation. Parameter schedule outputs in buffers six and seven
are left in place. Buffer eight contains the final normalized matrix, and buffer nine holds
the two exponents, norm and correction for the solver and its subsequent output pass. -/
def MatrixPreparation.memory {K : Type} {F : WordFormat K} {N : ℕ} {x : ℕ → K} {peak : K}
    (v : MatrixPreparation F N x peak) (s : Mem K) : Mem K :=
  let s := (s.upd (9, 0) v.leading).upd (9, 1) (F.neg v.leading)
  let s := s.updBlock (8, 0) ((List.range N).map v.first)
  let s := (s.upd (9, 2) v.norm).upd (9, 3) v.correction
  let s := (s.upd (9, 0) v.exponent).upd (9, 1) (F.neg v.exponent)
  s.updBlock (8, 0) ((List.range N).map v.normalized)

private theorem frame_ok {O K : Type} {I : Interp O ScalarIndex.Queries K} {τ : Tape K}
    {s t : Mem K} {c : Stmt O ScalarIndex.Queries} {ρ : Env} {ds : List IExp}
    {ops : List Operand} {d : List ℕ} {a : List (ℕ × ℕ)}
    (hd : IExp.evalList ρ.idx ds = some d) (ha : Operand.evalList ρ ops = some a)
    (hl : s.Live a) (hc : eval I τ c (Env.frame d a) s = some t) :
    eval I τ (.frame ds ops c) ρ s = some t := by
  simp only [eval, hd, ha, Option.bind_some, if_pos hl, hc]

private theorem call_ok {O K : Type} {I : Interp O ScalarIndex.Queries K} {τ : Tape K}
    {s : Mem K} {ρ : Env} {op : O} {ins outs : List Operand}
    {f : List K → Option K} {args : List (ℕ × ℕ)} {z : ℕ × ℕ} {vs : List K} {v : K}
    (hc : ScalarCall I op f) (ha : Operand.evalList ρ ins = some args)
    (ho : Operand.evalList ρ outs = some [z]) (hl : s.Live (args ++ [z]))
    (hr : args.mapM s.store.cellFn = some vs) (hz : z.2 < s.store.len z.1)
    (hw : f vs = some v) :
    eval I τ (.call op [] ins outs) ρ s = some (s.upd z v) := by
  change (Operand.evalList ρ ins).bind _ = _
  rw [ha]; change (Operand.evalList ρ outs).bind _ = _
  rw [ho]; exact hc args z τ s vs v hl hr hz hw

private theorem seq_ok {O K : Type} {I : Interp O ScalarIndex.Queries K} {τ : Tape K}
    {s t u : Mem K} {ρ : Env} {a b : Stmt O ScalarIndex.Queries}
    (ha : eval I τ a ρ s = some t) (hb : eval I τ b ρ t = some u) :
    eval I τ (a.seq b) ρ s = some u := by
  rw [eval, ha]; exact hb

private theorem embed_eval {K O : Type} {F : WordFormat K} {I : Interp O ScalarIndex.Queries K}
    {embed : SampledBinary.Operation → O} {τ : Tape K}
    (hw : I.link (fun o => .inr (embed o)) = SampledBinary.interp F)
    {c : Stmt SampledBinary.Operation ScalarIndex.Queries} {ρ : Env} {u z : Mem K}
    (h : eval (SampledBinary.interp F) τ c ρ u = some z) :
    eval I τ (c.link (fun o => .inr (embed o))) ρ u = some z := by
  rw [run_link, hw]; exact h

/-- The nine instructions and framed calls in the executable preparation half produce
exactly the normalized matrix and exponent in `MatrixPreparation.memory`. The schedule and
norm have separate operational contracts, allowing both concrete choices of dense kernels. -/
theorem prepare_eval {K O : Type} (F : WordFormat K) (I : Interp O ScalarIndex.Queries K)
    (embed : SampledBinary.Operation → O) (lower : Table AutomaticOp O ScalarIndex.Queries)
    (hword : I.link (fun o => .inr (embed o)) = SampledBinary.interp F)
    (τ : Tape K) (n a b : ℕ) {m s : Mem K} (lm : m.store.length = 10)
    (schedule : eval I τ ((automaticSchedule (Op := AutomaticOp)).link lower) (parameterFrame n) m =
      some s) (ls : s.store.length = 10)
    {peak : K} {x : ℕ → K} (v : MatrixPreparation F (2 * (n * n)) x peak)
    (hpeak : s.store.get 5 0 = some peak) (hx : s.store.HoldsVec 0 0 (2 * (n * n)) x)
    (rb : 2 * (n * n) ≤ s.store.len 8) (rk : 4 ≤ s.store.len 9)
    (norm : ∀ t : Mem K, t.store.length = 10 → 4 ≤ t.store.len 9 →
      t.store.readBlock 8 0 (2 * (n * n)) = some ((List.range (2 * (n * n))).map v.first) →
      eval I τ ((Schur.frobNormStage (O := AutomaticOp)).link lower)
        (Env.frame [n] [(8, 0), (9, 2)]) t = some (t.upd (9, 2) v.norm)) :
    eval I τ (nonzeroStages embed lower).1 (nonzeroFrame n a b) m = some (v.memory s) := by
  let N := 2 * (n * n)
  let s₁ := s.upd (9, 0) v.leading
  let s₂ := s₁.upd (9, 1) (F.neg v.leading)
  let s₃ := s₂.updBlock (8, 0) ((List.range N).map v.first)
  let s₄ := s₃.upd (9, 2) v.norm
  let s₅ := s₄.upd (9, 3) v.correction
  let s₆ := s₅.upd (9, 0) v.exponent
  let s₇ := s₆.upd (9, 1) (F.neg v.exponent)
  have liftCall {op : SampledBinary.Operation} {f : List K → Option K}
      (hh : ScalarCall (SampledBinary.interp F) op f) : ScalarCall I (embed op) f := by
    rw [← hword] at hh
    exact hh
  have level : s₁.store.get 9 0 = some v.leading := by
    simp [s₁, Mem.upd, Store.get_upd_self (show 0 < s.store.len 9 by omega)]
  have xx₂ : s₂.store.HoldsVec 0 0 N x := by
    intro i hi
    simpa [s₂, s₁, Mem.upd, Store.get_upd_of_buf_ne] using hx i hi
  have hk₂ : s₂.store.get 9 1 = some (F.neg v.leading) := by
    change (s₁.store.upd 9 1 _).get 9 1 = _
    apply Store.get_upd_self
    simp [s₁]; omega
  have scale₁ := scaleComponents_eval F (τ := τ) (x := (0, 0)) (k := (9, 1)) (y := (8, 0))
    xx₂ hk₂ (by simpa [s₂, s₁, N] using rb) (Or.inl (by norm_num)) (by norm_num) v.first_eq
  have cwords : s₃.store.readBlock 8 0 N = some ((List.range N).map v.first) := by
    apply Store.readBlock_updBlock_same (by simp)
    simpa [s₂, s₁, N] using rb
  have hn := norm s₃ (by simp [s₃, s₂, s₁, ls]) (by simpa [s₃, s₂, s₁] using rk) cwords
  have hnget : s₄.store.get 9 2 = some v.norm := by
    change (s₃.store.upd 9 2 _).get 9 2 = _
    apply Store.get_upd_self
    simp [s₃, s₂, s₁]; omega
  have hupper := upperEval F (τ := τ) (x := (9, 2)) (z := (9, 3)) hnget
    (by simp [s₄, s₃, s₂, s₁]; omega) v.correction_eq
  have second : s₅.store.get 9 3 = some v.correction := by
    change (s₄.store.upd 9 3 _).get 9 3 = _
    apply Store.get_upd_self
    simp [s₄, s₃, s₂, s₁]; omega
  have first : s₅.store.get 9 0 = some v.leading := by
    simpa [s₅, s₄, s₃, s₂, Mem.upd, Mem.updBlock, Store.get_upd_of_idx_ne,
      Store.get_updBlock_of_buf_ne] using level
  have total : s₆.store.get 9 0 = some v.exponent := by
    change (s₅.store.upd 9 0 _).get 9 0 = _
    apply Store.get_upd_self
    simp [s₅, s₄, s₃, s₂, s₁]; omega
  have inv : s₇.store.get 9 1 = some (F.neg v.exponent) := by
    change (s₆.store.upd 9 1 _).get 9 1 = _
    apply Store.get_upd_self
    simp [s₆, s₅, s₄, s₃, s₂, s₁]; omega
  have xx₇ : s₇.store.HoldsVec 0 0 N x := by
    intro i hi
    simpa [s₇, s₆, s₅, s₄, s₃, Mem.upd, Mem.updBlock, Store.get_upd_of_buf_ne,
      Store.get_updBlock_of_buf_ne] using xx₂ i hi
  have scale₂ := scaleComponents_eval F (τ := τ) (x := (0, 0)) (k := (9, 1)) (y := (8, 0))
    xx₇ inv (by simpa [s₇, s₆, s₅, s₄, s₃, s₂, s₁, N] using rb) (Or.inl (by norm_num))
    (by norm_num) v.normalized_eq
  apply seq_ok (frame_ok rfl rfl (by simp [Mem.Live, lm]) schedule)
  apply seq_ok (call_ok (s := s) (args := [(5, 0)]) (z := (9, 0))
    (liftCall (scalarBinary F .exponent)) rfl rfl
    (by simp [Mem.Live, ls]) (by simp [List.mapM_cons, Store.cellFn, hpeak])
    (by change 0 < s.store.len 9; omega) v.leading_eq)
  apply seq_ok (call_ok (s := s₁) (args := [(9, 0)]) (z := (9, 1)) (vs := [v.leading])
    (liftCall (scalarBasic F .neg)) rfl rfl (by simp [Mem.Live, s₁, ls])
    (by simp [List.mapM_cons, Store.cellFn, level]) (by simp [s₁]; omega) rfl)
  apply seq_ok (frame_ok rfl rfl (by simp [Mem.Live, s₂, s₁, ls]) (embed_eval hword scale₁))
  apply seq_ok (frame_ok rfl rfl (by simp [Mem.Live, s₃, s₂, s₁, ls]) hn)
  apply seq_ok (frame_ok rfl rfl (by simp [Mem.Live, s₄, s₃, s₂, s₁, ls]) (embed_eval hword hupper))
  apply seq_ok (call_ok (s := s₅) (args := [(9, 0), (9, 3)]) (z := (9, 0))
    (liftCall (scalarBasic F .add)) rfl rfl (by
    simp [Mem.Live, s₅, s₄, s₃, s₂, s₁, ls])
    (by simp [List.mapM_cons, Store.cellFn, first, second])
    (by simp [s₅, s₄, s₃, s₂, s₁]; omega) v.exponent_eq)
  apply seq_ok (call_ok (s := s₆) (args := [(9, 0)]) (z := (9, 1)) (vs := [v.exponent])
    (liftCall (scalarBasic F .neg)) rfl rfl (by
    simp [Mem.Live, s₆, s₅, s₄, s₃, s₂, s₁, ls])
    (by simp [List.mapM_cons, Store.cellFn, total])
    (by simp [s₆, s₅, s₄, s₃, s₂, s₁]; omega) rfl)
  exact frame_ok rfl rfl (by simp [Mem.Live, s₆, s₅, s₄, s₃, s₂, s₁, ls]) (embed_eval hword scale₂)

end NLAlib.SpectralBisection.BinaryPrograms
