/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuRoundedResidual

/-!
# Element-growth bound for LAPACK unblocked LU

A bound on the largest magnitude in the actual active Schur rectangles gives a simple
uniform estimate for the entrywise residual. Partial pivoting controls the stored
multipliers even on the shared-reciprocal path.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

variable {m n : Nat}

/-- Per-stage coefficient against an upper bound on active Schur entries. The rank-one
product uses a computed multiplier whose magnitude can exceed one by two roundings. -/
def growthCoefficient (u : ℚ) : ℚ := u + (2 * u + u ^ 2) * (1 + (2 * u + u ^ 2))

/-- Pivot maximality bounds every stored subdiagonal multiplier after either division path. -/
theorem abs_stored_multiplier_le (op : RoundedOps) {u sf : ℚ} (hu : 0 ≤ u)
    (a : Rect m n) (k : Fin (min m n)) (i : Fin m) (hi : k.val < i.val)
    (hmax : |a i (stageCol k)| ≤ |a (stageRow k) (stageCol k)|)
    (hr : StageRange op u sf a k) :
    |roundedColumn op sf a k i (stageCol k)| ≤ 1 + (2 * u + u ^ 2) := by
  let p := a (stageRow k) (stageCol k)
  let c := a i (stageCol k)
  let d := 2 * u + u ^ 2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  by_cases hp : p = 0
  · have hv : a (stageRow k) (stageCol k) = 0 := hp
    have hc : a i (stageCol k) = 0 := by simpa [hv] using hmax
    rw [roundedColumn_zero op sf a k hv, hc, abs_zero]
    positivity
  · let l := op.multiplier sf p c
    have hl : roundedColumn op sf a k i (stageCol k) = l := by
      have hn : a (stageRow k) (stageCol k) ≠ 0 := hp
      simp [roundedColumn, hi, hn, l, p, c]
    have hres := op.abs_multiplier_residual_le hu hp (hr.column i hi hp)
    have hcoef : (if sf ≤ |p| then 2 * u + u ^ 2 else u) ≤ d := by
      split_ifs <;> dsimp [d] <;> nlinarith [sq_nonneg u]
    have hmul : |p * l - c| ≤ d * |c| :=
      hres.trans (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _))
    rw [hl]
    apply le_of_mul_le_mul_left (a := |p|) _ (abs_pos.mpr hp)
    calc |p| * |l| = |(p * l - c) + c| := by rw [sub_add_cancel, abs_mul]
         _ ≤ |p * l - c| + |c| := abs_add_le _ _
         _ ≤ d * |c| + |c| := add_le_add hmul (le_refl _)
         _ ≤ d * |p| + |p| := add_le_add (mul_le_mul_of_nonneg_left hmax hd) hmax
         _ = _ := by dsimp [d]; ring

/-- Growth controls each applied error charge, with exact entries above or to the
left of the active block attracting no charge. -/
private theorem stageBudget_le_growth (op : RoundedOps) {u sf G : ℚ} (hu : 0 ≤ u) (hG : 0 ≤ G)
    (a : Rect m n) (k : Fin (min m n))
    (hm : ∀ i : Fin m, k.val < i.val → |a i (stageCol k)| ≤ |a (stageRow k) (stageCol k)|)
    (he : ∀ i j, k.val ≤ i.val → k.val ≤ j.val → |a i j| ≤ G)
    (hr : StageRange op u sf a k) (i : Fin m) (j : Fin n) :
    stageBudget op u sf a k i j ≤ growthCoefficient u * G := by
  let d := 2 * u + u ^ 2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hcoeff : d ≤ growthCoefficient u := by
    change d ≤ u + d * (1 + d)
    nlinarith [sq_nonneg d]
  unfold stageBudget
  split
  · rename_i h
    obtain ⟨hi, rfl⟩ := h
    have hc : (if sf ≤ |a (stageRow k) (stageCol k)| then 2 * u + u ^ 2 else u) ≤ d := by
      split_ifs <;> dsimp [d] <;> nlinarith [sq_nonneg u]
    exact mul_le_mul (hc.trans hcoeff) (he i (stageCol k) hi.le le_rfl)
      (abs_nonneg _) (hd.trans hcoeff)
  · split
    · rename_i h
      obtain ⟨hi,hj⟩ := h
      have hl := abs_stored_multiplier_le op hu a k i hi (hm i hi) hr
      have hw := he (stageRow k) j le_rfl hj.le
      rw [abs_mul]
      calc _ ≤ u * G + d * ((1 + d) * G) :=
                  add_le_add (mul_le_mul_of_nonneg_left (he i j hi.le hj.le) hu)
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul hl hw (abs_nonneg _) (by linarith)) hd)
           _ = _ := by unfold growthCoefficient; dsimp [d]; ring
    · exact mul_nonneg (hd.trans hcoeff) hG

/-- An a posteriori growth bound for each entry of the factorization residual.
`G` bounds the active Schur entries seen at the starts of the actual pivot stages.
The coefficient is multiplied by the number of columns processed, `min m n`. -/
theorem RoundedTrace.abs_factor_residual_le_growth {op : RoundedOps} {u sf G : ℚ}
    (hu : 0 ≤ u) (hG : 0 ≤ G) {a : Rect m n} {piv : Fin (min m n) → Fin m}
    (tr : RoundedTrace op sf a piv)
    (hp : ∀ k : Fin (min m n), StagePivot (tr.snap k.val) k (piv k))
    (hr : ∀ k : Fin (min m n), StageRange op u sf (swapRows (tr.snap k.val) k (piv k)) k)
    (growth : ∀ k : Fin (min m n), ∀ i j, k.val ≤ i.val → k.val ≤ j.val →
      |tr.snap k.val i j| ≤ G) (i : Fin m) (j : Fin n) :
    let d := min m n
    let out := tr.snap d
    |a (pivotOrder piv d i) j - (packedLower out * packedUpper out) i j| ≤
      d * growthCoefficient u * G := by
  apply (tr.abs_factor_residual_le hu hp hr i j).trans
  suffices hi : ∀ s, s ≤ min m n → ∀ r : Fin m,
      errorSum op u sf tr.snap piv s r j ≤ s * growthCoefficient u * G by
    exact hi (min m n) le_rfl i
  intro s
  induction s with
  | zero => simp [errorSum]
  | succ s ih =>
    intro hs r
    have hk : s < min m n := by omega
    let k : Fin (min m n) := ⟨s, hk⟩
    let τ := Equiv.swap (stageRow k) (piv k)
    have hτ (v : Fin m) (hv : k.val ≤ v.val) : k.val ≤ (τ v).val := by
      by_cases h : v = stageRow k
      · subst v; simpa [τ] using (hp k).active
      by_cases h' : v = piv k
      · subst v; simp [τ, stageRow]
      simpa [τ, Equiv.swap_apply_of_ne_of_ne h h'] using hv
    have hmax (v : Fin m) (hv : k.val < v.val) :=
      (hp k).maximal (τ v) (hτ v hv.le)
    have hg := stageBudget_le_growth op hu hG (swapRows (tr.snap s) k (piv k)) k
      (by intro v hv; simpa [swapRows, τ] using hmax v hv)
      (fun v c hv hc => growth k (τ v) c (hτ v hv) hc) (hr k) r j
    simp only [errorSum, dif_pos hk]
    exact (add_le_add (ih (by omega) (τ r)) hg).trans_eq (by push_cast; ring)

end NLAlib.Fortran.Lu
