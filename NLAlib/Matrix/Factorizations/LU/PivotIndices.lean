/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import Mathlib.Data.List.GetD
public import NLAlib.Matrix.Factorizations.LU.ApplyLog

/-!
# Exporting stored pivot indices

LAPACK `DGETRF`/`DGETF2` use one-based current-position exchange partners in `IPIV`;
`DGETC2` uses the same convention for both `IPIV` and `JPIV`. The library's factorization
histories are zero-based exchange partners. This actual bounded-query/index-literal loop
exports those same choices with one added to each index. It does not compute a final row
order, change tie policy, introduce pivot safeguarding, or manufacture an `INFO` status.
The output is a word block with proved decoded integer values, not a Fortran INTEGER ABI.

History length and row range are independent: rectangular GETRF uses
`steps = min(m,n)` and `rows = m`; GETC2 uses its order for both. Subtracting one recovers
the same bounded exchange partner. For square full histories, the existing
`luPivotPermutation` decoder and forward/reverse replay keep their existing meanings.
In particular, the permutation matrix in LAPACK's factorization formula is the inverse
of the library's forward row action.

Corresponding LAPACK v3.12.1 source:
<https://raw.githubusercontent.com/Reference-LAPACK/lapack/v3.12.1/SRC/dgetf2.f>

## Main results

* `NLAlib.LU.exportPivotIndices_meets`: actual one-based pivot-index export.
* `NLAlib.LU.exportPivotIndicesSpec_decode`: read the export at a known recorded history.
-/

@[expose] public section

namespace NLAlib.LU

open Ops

variable {K Op Tst : Type} [Has IndexOp Op] [Has IdxTst Tst]

/-- Export zero-based bounded exchange partners as one-based index literals. Each source
word is consumed through the actual bounded index query; no scalar addition is executed.
The original log is retained and the output is separate. The dimensions are history length
and partner range, independently. Both row and column logs qualify. -/
def exportPivotIndices : Routine Op Tst := routine% [steps, rows] (H : steps) → (IPIV : steps) {
  for k < steps {
    let row ← index (Has.inj IdxTst.toNat) (H[k]) ≤ rows - 1;
    call (Has.inj IndexOp.lit) [row + 1] () → (IPIV[k])
  }
}

variable [Inhabited K]

/-- A bounded zero-based log is retained, and each reported word decodes to the corresponding
one-based exchange partner. Activity of GETRF pivots is preserved when supplied by the
factorization; it is not required for exporting a general LASWP history. -/
def exportPivotIndicesSpec (dec : K → ℝ) (bound : ℕ) : Routine.Spec K :=
  spec% [steps, rows] (hs) → (ipiv) requires
    (0 < steps → rows ≤ bound) ∧
      ∃ p : Fin steps → Fin rows, ∀ i : Fin steps, dec (vec hs i.val) = (p i).val
  ensures ∃ p : Fin steps → Fin rows,
    (∀ i : Fin steps, dec (vec hs i.val) = (p i).val) ∧
    ∀ i : Fin steps, dec (vec ipiv i.val) = ((p i).val + 1 : ℕ)

private theorem decodedPivotIndices_append {dec : K → ℝ} {steps rows k : ℕ}
    {p : Fin steps → Fin rows} {ys : List K} {w : K} (hk : k < steps) (hlen : ys.length = k)
    (hprev : ∀ i : Fin steps, i.val < k → dec (vec ys i.val) = ((p i).val + 1 : ℕ))
    (hw : dec w = ((p ⟨k, hk⟩).val + 1 : ℕ)) :
    ∀ i : Fin steps, i.val < k + 1 → dec (vec (ys ++ [w]) i.val) = ((p i).val + 1 : ℕ) := by
  intro i hi
  by_cases hik : i.val < k
  · change dec ((ys ++ [w]).getD i.val default) = _
    rw [List.getD_append ys [w] default i.val (by omega)]
    exact hprev i hik
  · have he : i = ⟨k, hk⟩ := Fin.ext (by change i.val = k; omega)
    subst i
    change dec ((ys ++ [w]).getD k default) = _
    rw [List.getD_append_right ys [w] default k (by omega), hlen, Nat.sub_self]
    exact hw

/-- Exact bounded natural literals and exact stored-index queries suffice for one-based
export. No scalar arithmetic accuracy, factorization or successful-run premise is needed.
The required literal allowance includes the partner range itself, since an exported index
may equal that range. Empty histories require no range allowance and execute no operations. -/
theorem exportPivotIndices_meets {M : Machine K} {I : Interp Op Tst K} {dec : K → ℝ}
    {bound : ℕ} (hlit : IsIndexLit M I) (hQ : IsToNat dec I)
    (hNat : IsExactNatLit dec M bound) :
    (exportPivotIndices (Op := Op) (Tst := Tst)).Meets I (exportPivotIndicesSpec dec bound) := by
  routine_intro [steps, rows] (H, IPIV) reads (hs)
  obtain ⟨hprecision, p, hlog⟩ := hpre
  have hstart : m.pos = m.pos ∧ ∃ ys : List K,
      m.store.readBlock IPIV.1 IPIV.2 0 = some ys ∧
      ∀ i : Fin steps, i.val < 0 → dec (vec ys i.val) = ((p i).val + 1 : ℕ) :=
    ⟨rfl, [], Store.readBlock_zero _ _ _, fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
  loop_inv (fun _ => Fp.blocks [IPIV] [steps])
    (fun k μ => μ.pos = m.pos ∧ ∃ ys : List K,
      μ.store.readBlock IPIV.1 IPIV.2 k = some ys ∧
      ∀ i : Fin steps, i.val < k → dec (vec ys i.val) = ((p i).val + 1 : ℕ))
    with k hk m₁ hfr hP
  case round =>
    obtain ⟨hpos, ys, hys, hdecoded⟩ := hP
    have hhs₁ : m₁.store.readBlock H.1 H.2 steps = some hs := by keep
    have hword := Store.get_of_readBlock hhs₁ hk default
    refine writes_bindIdx_of_decode_nat hQ rfl rfl hword (hlog ⟨k, hk⟩)
      (by have := (p ⟨k, hk⟩).isLt; omega) ?_
    step hlit as m₂ hfr₂ ⟨hpos₂, w, hw, hindex⟩
    have he : M.lit ((p ⟨k, hk⟩).val + 1 : ℕ) = w := by
      simpa [Machine.indexFn] using hindex
    subst w
    simp only [Machine.indexFn, Nat.add_zero] at hpos₂
    refine ⟨hpos₂.trans hpos, ys ++ [M.lit ((p ⟨k, hk⟩).val + 1 : ℕ)],
      Store.readBlock_succ_of (by keep) hw, ?_⟩
    exact decodedPivotIndices_append hk (Store.length_of_readBlock hys) hdecoded
      (hNat _ (by
        have := (p ⟨k, hk⟩).isLt
        have := hprecision (Nat.zero_lt_of_lt hk)
        omega))
  case exit =>
    rintro m₁ _ ⟨hpos, ys, hys, hdecoded⟩
    exact ⟨hpos, [ys], Mem.readBlocks_of_cons hys rfl, p, hlog, fun i => hdecoded i i.isLt⟩

omit [Has IndexOp Op] [Has IdxTst Tst] in
/-- The exported values belong to the particular history supplied by a factorization or a
replay specification. Existing log uniqueness identifies that history; no second permutation
decoder is introduced. This applies to both row and column histories independently. -/
theorem exportPivotIndicesSpec_decode {dec : K → ℝ} {steps rows bound : ℕ}
    {hs ipiv : List K} {τ : Tape K}
    (hpost : (exportPivotIndicesSpec dec bound).post [steps, rows] τ [hs] [ipiv])
    (p : Fin steps → Fin rows) (hlog : ∀ i : Fin steps, dec (vec hs i.val) = (p i).val) :
    ∀ i : Fin steps, dec (vec ipiv i.val) = ((p i).val + 1 : ℕ) := by
  obtain ⟨q, hq, hindices⟩ := hpost
  obtain rfl := decodedPivotLog_unique hq hlog
  exact hindices

omit [Inhabited K] in
/-- Empty export skips every query, literal and operand access, even for missing or aliased
handles. This is the actual body behavior, independently of any machine model. -/
theorem eval_exportPivotIndices_zero (I : Interp Op Tst K) (τ : Tape K)
    (rows : ℕ) (args : List (ℕ × ℕ)) (m : Mem K) :
    Ops.eval I τ (exportPivotIndices (Op := Op) (Tst := Tst)).body
      (Env.frame [0, rows] args) m = some m := by
  rfl

end NLAlib.LU
