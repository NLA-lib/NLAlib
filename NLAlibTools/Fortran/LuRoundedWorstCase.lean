/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedOutput

/-!
# A priori growth in rounded DGETF2

A partial-pivoted update increases the largest active magnitude by a factor of at most
two in exact arithmetic. The rounded bound also accounts for the multiplier error
and the error of the actual rank-one update. This gives a conservative estimate
using only an input magnitude bound and the matrix dimensions.

## Main results

* `RoundedTrace.abs_factor_residual_le_input` eliminates the intermediate growth hypothesis.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

variable {m n : Nat}

/-- One-step worst-case magnitude increase for the active submatrix, including rounded
multiplier formation and the trailing update. This equals two when u is zero. -/
def activeGrowth (u : ℚ) : ℚ := 2 + (2 * u + u ^ 2) + growthCoefficient u

private theorem one_le_activeGrowth {u : ℚ} (hu : 0 ≤ u) : 1 ≤ activeGrowth u := by
  unfold activeGrowth growthCoefficient
  have hd : 0 ≤ 2 * u + u ^ 2 := by positivity
  nlinarith [mul_nonneg hd (by linarith : 0 ≤ 1 + (2 * u + u ^ 2))]

private theorem update_magnitude (op : RoundedOps) {u G b l r : ℚ}
    (hu : 0 ≤ u) (hb : |b| ≤ G) (hw : |r| ≤ G)
    (hl : |l| ≤ 1 + (2 * u + u ^ 2)) (hr : op.UpdateRange u b l r) :
    |op.update b l r| ≤ G * activeGrowth u := by
  let d := 2 * u + u ^ 2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hp : |l * r| ≤ (1 + d) * G := by
    rw [abs_mul]
    exact mul_le_mul hl hw (abs_nonneg _) (by linarith)
  have he : |op.update b l r - (b - l * r)| ≤ u * G + d * ((1 + d) * G) :=
    hr.trans (add_le_add (mul_le_mul_of_nonneg_left hb hu) (mul_le_mul_of_nonneg_left hp hd))
  calc |op.update b l r| = |(op.update b l r - (b - l * r)) + (b - l * r)| := by
         rw [sub_add_cancel]
       _ ≤ |op.update b l r - (b - l * r)| + |b - l * r| := abs_add_le _ _
       _ ≤ (u * G + d * ((1 + d) * G)) + (G + (1 + d) * G) :=
         add_le_add he ((abs_sub _ _).trans (add_le_add hb hp))
       _ = G * activeGrowth u := by unfold activeGrowth growthCoefficient; dsimp [d]; ring

private theorem step_magnitude (op : RoundedOps) {u sf G : ℚ} (hu : 0 ≤ u)
    (a : Rect m n) (k : Fin (min m n)) (p : Fin m) (hp : StagePivot a k p)
    (he : ∀ i j, k.val ≤ i.val → k.val ≤ j.val → |a i j| ≤ G)
    (hr : StageRange op u sf (swapRows a k p) k) (i : Fin m) (j : Fin n)
    (hi : k.val < i.val) (hj : k.val < j.val) :
    |roundedStep op sf a k p i j| ≤ G * activeGrowth u := by
  let s := swapRows a k p
  let τ := Equiv.swap (stageRow k) p
  have hs (v : Fin m) (hv : k.val ≤ v.val) : k.val ≤ (τ v).val := by
    by_cases h : v = stageRow k
    · subst v; simpa [τ] using hp.active
    by_cases h' : v = p
    · subst v; simp [τ, stageRow]
    simpa [τ, Equiv.swap_apply_of_ne_of_ne h h'] using hv
  have hm : |s i (stageCol k)| ≤ |s (stageRow k) (stageCol k)| := by
    simpa [s, swapRows, τ] using hp.maximal (τ i) (hs i hi.le)
  have hl := abs_stored_multiplier_le op hu s k i hi hm hr
  have hb := he (τ i) j (hs i hi.le) hj.le
  have hw := he (τ (stageRow k)) j (hs _ (le_refl k.val)) hj.le
  have hupdate := update_magnitude op hu hb hw hl (hr.trailing i j hi hj)
  have hkj : j ≠ stageCol k := by intro hh; subst j; exact Nat.lt_irrefl _ hj
  simpa [roundedStep, roundedGer, roundedColumn, hj, hi, hkj, s, τ, swapRows] using hupdate

/-- Every entry remaining after s stages is bounded by the initial magnitude bound times
the worst-case per-stage amplification raised to s. -/
theorem RoundedTrace.abs_active_le_input {op : RoundedOps} {u sf H : ℚ} (hu : 0 ≤ u)
    {a : Rect m n} {piv : Fin (min m n) → Fin m}
    (tr : RoundedTrace op sf a piv) (hp : ∀ k : Fin (min m n), StagePivot (tr.snap k.val) k (piv k))
    (hr : ∀ k : Fin (min m n), StageRange op u sf (swapRows (tr.snap k.val) k (piv k)) k)
    (ha : ∀ i j, |a i j| ≤ H) (s : Nat) (hs : s ≤ min m n) (i : Fin m) (j : Fin n)
    (hi : s ≤ i.val) (hj : s ≤ j.val) : |tr.snap s i j| ≤ H * activeGrowth u ^ s := by
  induction s generalizing i j with
  | zero => simpa [tr.initial] using ha i j
  | succ s ih =>
    let k : Fin (min m n) := ⟨s, by omega⟩
    let G := H * activeGrowth u ^ s
    have h := step_magnitude op hu (G := G) (tr.snap s) k (piv k) (hp k)
      (fun i j hi hj => ih (by omega) i j hi hj) (hr k) i j hi hj
    rw [tr.next k]
    simpa [G, pow_succ, mul_assoc] using h

/-- A uniform componentwise backward-error bound from the input alone: each active
matrix can grow by at most one worst-case factor per preceding stage. As in the
growth-sensitive bound, range is required only at operations reached on this input. -/
theorem RoundedTrace.abs_factor_residual_le_input {op : RoundedOps} {u sf H : ℚ} (hu : 0 ≤ u)
    (hH : 0 ≤ H) {a : Rect m n} {piv : Fin (min m n) → Fin m}
    (tr : RoundedTrace op sf a piv) (hp : ∀ k : Fin (min m n), StagePivot (tr.snap k.val) k (piv k))
    (hr : ∀ k : Fin (min m n), StageRange op u sf (swapRows (tr.snap k.val) k (piv k)) k)
    (ha : ∀ i j, |a i j| ≤ H) (i : Fin m) (j : Fin n) :
    let d := min m n
    let out := tr.snap d
    |a (pivotOrder piv d i) j - (packedLower out * packedUpper out) i j| ≤
      d * growthCoefficient u * (H * activeGrowth u ^ (d - 1)) := by
  have hc := one_le_activeGrowth hu
  apply tr.abs_factor_residual_le_growth hu (mul_nonneg hH (pow_nonneg (by linarith) _)) hp hr
  intro k i j hi hj
  apply (tr.abs_active_le_input hu hp hr ha k.val k.isLt.le i j hi hj).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (by omega)) hH

namespace RoundedRun

/-- The packed matrix identified in the returned caller buffer obeys an input-only
worst-case residual estimate when every stored input magnitude is at most H. -/
theorem OutputFacts.abs_factor_residual_le_input {op : RoundedOps} {u H : ℚ} (hu : 0 ≤ u)
    (hH : 0 ≤ H) {x : Call m n} {pick : Selector m n} {s : Frame m n}
    {μ : Ops.Mem Value} (h : OutputFacts op u x pick s μ) (hr : InRange op u x pick s)
    (ha : ∀ i j, |s.a i j| ≤ H) (i : Fin m) (j : Fin n) :
    let d := min m n
    let out := (finished op x pick s).a
    |s.a (pivotOrder (selected op x pick s) d i) j - (packedLower out * packedUpper out) i j| ≤
      d * growthCoefficient u * (H * activeGrowth u ^ (d - 1)) :=
  (trace op x pick s).abs_factor_residual_le_input hu hH h.maximum hr ha i j

end RoundedRun

end NLAlib.Fortran.Lu
