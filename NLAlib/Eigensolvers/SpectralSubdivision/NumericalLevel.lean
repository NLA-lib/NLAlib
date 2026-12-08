/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralSubdivision.LevelTail

/-!
# Backward error on the successful native level

The numerical witness of a horizontal cut is expressed in coordinates rotated
by minus the imaginary unit. Undoing that rotation supplies the same coupling
bound as for a vertical cut. Scalar parents keep their identity bases.

## Main results

* `NLAlib.SpectralSubdivision.LevelRefinement.accuracy_of_scan` proves the
  error bounds on the output of the full native level from its actual scan results.
-/

@[expose] public section
namespace NLAlib.SpectralSubdivision

open Ops
open scoped Matrix

/-- The unit scalar mapping the selected axis to the real axis. -/
def axisMultiplier (ax : Fin 2) : ℂ := if ax.val = 0 then 1 else -Complex.I

/-- Both cut orientations preserve complex modulus. -/
theorem axis_norm (ax : Fin 2) : ‖axisMultiplier ax‖ = 1 := by
  unfold axisMultiplier
  split <;> simp

/-- The actual words selected by a horizontal or vertical cut decode to the rotated parent. -/
theorem oriented_parent_eq {K : Type} {n : ℕ} {rs : List (ℕ × ℕ)}
    (hp : IsRangePartition n rs) {M : Machine K} {dec : K → ℝ} {u : ℝ}
    (hm : StdModel u dec M) (ax : Fin 2) (A : ℕ → ℕ → K × K) (a : ↥rs.toFinset) :
    let S := Matrix.of fun (i j : Fin n) => A i j
    let row := fun i : Fin a.val.2 => partitionRows hp ⟨a,i⟩
    decodeMatrix dec (orientedParent M ax A a.val.1 a.val.2) =
      axisMultiplier ax • (decodeMatrix dec S).submatrix row row := by
  intro S row
  ext i j : 1
  by_cases axis : ax.val = 0
  · simp only [orientedParent,axisMultiplier,axis,if_true,one_smul]
    rfl
  · simp only [axisMultiplier,axis,if_false,Matrix.smul_apply,smul_eq_mul,
      decodeMatrix,Matrix.map_apply,orientedParent,Matrix.of_apply]
    change decodeComplex dec ((A (a.val.1+i) (a.val.1+j)).2,M.neg (A (a.val.1+i) (a.val.1+j)).1) =
      -Complex.I * decodeComplex dec (A (a.val.1+i) (a.val.1+j))
    apply Complex.ext <;> simp [decodeComplex,hm.neg]

private theorem coupling_of_rotation {m l r : Type*} [Fintype m] [Fintype l] [Fintype r]
    (U D D' : Matrix m m ℂ) (rows : l → m) (cols : r → m) (z : ℂ) (hz : ‖z‖ = 1)
    (eq : D' = z • D) {ε : ℝ} (pos : 0 ≤ ε) (size : specNorm D ≤ 2)
    (bound : specNorm ((Uᴴ * D' * U).submatrix rows cols) ≤ 2 * ε * specNorm D') :
    specNorm ((Uᴴ * D * U).submatrix rows cols) ≤ 4 * ε := by
  subst D'
  have sub : (z • (Uᴴ * D * U)).submatrix rows cols = z • (Uᴴ * D * U).submatrix rows cols := rfl
  rw [Matrix.mul_smul,Matrix.smul_mul,sub,specNorm_smul,specNorm_smul,
    hz,one_mul,one_mul] at bound
  exact bound.trans (by calc
    _ ≤ 2*ε*2 := by gcongr
    _ = _ := by ring)

private theorem local_unitary {K : Type} {M : Machine K} {dec : K → ℝ} {u s : ℝ}
    (hm : StdModel u dec M) (one : dec (M.lit 1) = 1) {q : ℕ → ℝ}
    {n : ℕ} {rs : List (ℕ × ℕ)} (hp : IsRangePartition n rs) (ax : Fin 2)
    (v : ↥rs.toFinset → Fin 2 → K) {w : K} (A : ℕ → ℕ → K × K)
    {cut} {a : ↥rs.toFinset} {d : ParentResult K a.val.2}
    (ok : ScanResult M dec ax v w A s q cut a d) (hr : d.rank ≤ a.val.2)
    (hs : 0 < s) (hq : q a.val.2 ≤ 1 / s ^ 2500) :
    let S := Matrix.of fun (i j : Fin n) => A i j
    let row := fun i : Fin a.val.2 => partitionRows hp ⟨a,i⟩
    let D := (decodeMatrix dec S).submatrix row row
    specNorm (decodeMatrix dec S) ≤ 2 →
    ∃ U : Matrix (Fin a.val.2) (Fin a.val.2) ℂ, HasOrthonormalCols U ∧
      specNorm (U - decodeMatrix dec d.basis) ≤ 1/s^2500 ∧
      specNorm ((Uᴴ * D * U).submatrix ((↑) : {i : Fin a.val.2 // d.rank ≤ i.val} → Fin a.val.2)
        (Fin.castLE hr)) ≤ 4/s^150 ∧ ∀ big : 1 < a.val.2,
      specNorm (rangeProjector (cut a big).projector -
        rangeProjector (U.submatrix id (Fin.castLE hr))) ≤ 1/s^150 := by
  intro S row D size
  dsimp only [ScanResult] at ok
  split at ok
  · rename_i big
    obtain ⟨Z,rfl,U,unit,near,angle,cpl⟩ := ok
    refine ⟨U,unit,near.trans hq,?_,fun _ => angle⟩
    have eq := oriented_parent_eq hp hm ax A a
    change _ = axisMultiplier ax • D at eq
    have inj : Function.Injective row := by
      intro i j e
      have h := congrArg Fin.val e
      change a.val.1+i.val = a.val.1+j.val at h
      exact Fin.ext (Nat.add_left_cancel h)
    have hD := (specNorm_submatrix_le (decodeMatrix dec S) inj inj).trans size
    exact (coupling_of_rotation U D _ _ _ _ (axis_norm ax) eq (by positivity) hD cpl).trans_eq
      (by ring)
  · rename_i small
    subst d
    let Id := Matrix.of fun i j : Fin a.val.2 => (if i = j then M.lit 1 else M.lit 0, M.lit 0)
    have eye : decodeMatrix dec Id = 1 := by
      ext i j : 1
      by_cases e : i = j <;> simp [Id,e,Matrix.one_apply,decodeMatrix,decodeComplex,hm.zero,one,
        Complex.ext_iff]
    refine ⟨1,by rw [hasOrthonormalCols_iff]; simp,?_,?_,fun big => False.elim (small big)⟩
    · change specNorm (1 - decodeMatrix dec Id) ≤ _
      rw [eye,sub_self,specNorm_zero]; positivity
    · have empty : IsEmpty {i : Fin a.val.2 // a.val.2 ≤ i.val} :=
        ⟨fun i => (not_le_of_gt i.val.isLt) i.property⟩
      have zero {l : Type} (W : Matrix {i : Fin a.val.2 // a.val.2 ≤ i.val} l ℂ) : W = 0 := by
        ext i; exact False.elim (empty.false i)
      exact (le_of_eq ((congrArg specNorm (zero _)).trans specNorm_zero)).trans (by positivity)

/-- The incoming tracked similarity propagates through the rounded products and
the rank-dependent truncation. The same exact local bases control the directional
range approximation and the error of every child compression. -/
theorem LevelRefinement.accuracy_of_scan {K : Type} {M : Machine K} {dec : K → ℝ}
    {n j : ℕ} (hn : 0 < n) {rs : List (ℕ × ℕ)} {hp : IsRangePartition n rs}
    (ax : Fin 2) (v : ↥rs.toFinset → Fin 2 → K) {w : K} (A : ℕ → ℕ → K × K)
    {s u Ω : ℝ} (hs : 256 ≤ s) {price : ℕ → ℝ} {mm : MatMulMap (K × K)}
    (hm : StdModel u dec M) (one : dec (M.lit 1) = 1)
    (hmul : IsMatMulErr (decodeComplex dec) u 0 Ω price mm)
    (q : ∀ k ≤ n, 0 ≤ price k * u ∧ price k * u ≤ 1 / s ^ 2500) (hΩ : s ^ 360 ≤ Ω)
    {cut} (R : LevelRefinement hp dec (ScanResult M dec ax v w A s (fun k => price k * u) cut))
    (root : Matrix (Fin n) (Fin n) ℂ) (hroot : specNorm root ≤ 3 / 2)
    (Q T : Matrix (Fin n) (Fin n) (K × K))
    (small : 6 * j / s ^ 2500 ≤ 1) (back : 34 * j * n / s ^ 150 ≤ 1 / 2) :
    let S := Matrix.of fun (i j : Fin n) => A i j
    let rank := fun a => (R.records a).rank
    let label := rangeLabel (N := n) (childRanges rs rank)
    let row := fun (a : ↥rs.toFinset) (i : Fin a.val.2) => partitionRows hp ⟨a,i⟩
    (decodeMatrix dec S).BlockTriangular (rangeLabel rs) →
    IsTrackedUnitarySimilar (6 * j / s ^ 2500) (34 * j * n / s ^ 150) 1 root (decodeMatrix dec Q)
      (decodeMatrix dec S) →
    decodeMatrix dec T = truncateToBlocks label
      (decodeMatrix dec (mm (mm (adjointWords M R.basis) S) R.basis)) →
    (decodeMatrix dec T).BlockTriangular label ∧ IsTrackedUnitarySimilar
      (6 * (j + 1) / s ^ 2500) (34 * (j + 1) * n / s ^ 150) 1 root
      (decodeMatrix dec (mm Q R.basis))
      (decodeMatrix dec T) ∧ ∃ U : ∀ a : ↥rs.toFinset, Matrix (Fin a.val.2) (Fin a.val.2) ℂ,
      (∀ a, HasOrthonormalCols (U a) ∧
        specNorm (((U a)ᴴ * (decodeMatrix dec S).submatrix (row a) (row a) * U a).submatrix
          ((↑) : {i : Fin a.val.2 // rank a ≤ i.val} → Fin a.val.2) (Fin.castLE (R.rank_le a))) ≤
          4 / s ^ 150 ∧ ∀ big : 1 < a.val.2,
        specNorm (rangeProjector (cut a big).projector -
          rangeProjector ((U a).submatrix id (Fin.castLE (R.rank_le a)))) ≤ 1 / s ^ 150) ∧
      ∀ a {k} (e : Fin k ↪ Fin a.val.2), (∀ i j, label (row a (e i)) = label (row a (e j))) →
        specNorm ((decodeMatrix dec T).submatrix (row a ∘ e) (row a ∘ e) -
          ((U a)ᴴ * (decodeMatrix dec S).submatrix (row a) (row a) * U a).submatrix e e) ≤
          30 / s ^ 150 := by
  intro S rank label row tri prev output
  have size : specNorm (decodeMatrix dec S) ≤ 2 := by linarith [prev.specNorm_le_add]
  have locals (a : ↥rs.toFinset) := local_unitary hm one hp ax v A (R.sound a) (R.rank_le a)
    (by linarith) (q _ (by have := (hp.2.1 _ (List.mem_toFinset.mp a.property)).2; omega)).2 size
  choose U unit near cpl angle using locals
  obtain ⟨tri',tracked,children⟩ := R.tracked hn U hs hm hmul Q S T tri
    (q n le_rfl).1 (q n le_rfl).2
    hΩ root hroot prev small back unit near cpl output
  exact ⟨tri',tracked,U,fun a => ⟨unit a,cpl a,angle a⟩,children⟩

end NLAlib.SpectralSubdivision
