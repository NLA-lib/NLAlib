/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.OracleFactors

/-!
# Truncation in factor coordinates

Compute the thin left frame of the first factor and truncate in those coordinates.
At ties the result is a best approximation, with the basis chosen on the smaller matrix.

## Main results

* `NLAlib.LowRank.Oracle.compress_writes` certifies the lifted factors.
-/

@[expose] public section

namespace NLAlib.LowRank.Oracle

open Ops Ops.RealKernels
open scoped Matrix

local notation "Op" => DenseSpectralOracleOp
local notation "MachineR" => Interp Op CmpTst ℝ
local notation "C" => EntryCodec.scalar ℝ

variable {m n l p : ℕ} {s : Mem ℝ} {I : MachineR} {τ : Tape ℝ}

local notation "ProgramR" => Routine Op CmpTst

variable {d b o z : ℕ}

/-- Number of retained singular vectors, clipped to the available thin frame. -/
abbrev retained (m n k : ℕ) := min k (thin m n)

/-- Right frame of the leading singular triplets. -/
noncomputable def leadingV (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin (retained m n k)) ℝ :=
  (svdV X).submatrix id (Fin.castLE (min_le_right k _))

/-- Multiplication by a leading frame keeps the weights, including exact zeros. -/
theorem mul_leadingV_mul_conjTranspose (X : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    X * leadingV X k * (leadingV X k)ᴴ = truncatedSVD X k := by
  rw [← mul_conjTranspose_svdV_eq_truncatedSVD]
  congr 1
  ext i j
  let f := Fin.castLE (min_le_right k (thin m n))
  change (X * svdV X) i (f j) = _
  rw [(isSVD_svdU_svdV X).mul_right_eq, Matrix.mul_diagonal]
  simp [f, thin]

/-- Lifting a truncated core is optimal even if the cutoff singular value is tied. -/
theorem isBestRankApprox_lift (Q : Matrix (Fin m) (Fin d) ℝ) (h : HasOrthonormalCols Q)
    (C₀ : Matrix (Fin d) (Fin n) ℝ) (k : ℕ) :
    IsBestRankApprox (Q * C₀) k (Q * truncatedSVD C₀ k) := by
  refine ⟨(Matrix.rank_mul_le_right _ _).trans (rank_truncatedSVD_le _ _), ?_⟩
  intro B hb
  rw [← Matrix.mul_sub, h.frobNorm_mul_left]
  refine ((isBestRankApprox_truncatedSVD C₀ k).frobNorm_sub_le (Qᴴ * B)
    ((Matrix.rank_mul_le_right _ _).trans hb)).trans ?_
  simpa only [Matrix.mul_sub, h.conjTranspose_mul_cancel_left] using
    h.frobNorm_conjTranspose_mul_le (Q * C₀ - B)

/-- Lift the leading components of a compressed matrix using a supplied left frame. -/
def liftFactors : ProgramR :=
  routine% [m, d, n, k] (Q : m * d, X : d * n) →
      (B : m * (k - (k - (d - (d - n)))) + (k - (k - (d - (d - n)))) * n) {
    let U ← alloc (d * (d - (d - n)));
    let S ← alloc (d - (d - n));
    let V ← alloc (n * (d - (d - n)));
    let T ← alloc (d * (k - (k - (d - (d - n)))));
    call (Has.inj SpectralOp.svd) [d, n] (X) → (U, S, V);
    call (Has.inj ProductOp.mul) [d, n, k - (k - (d - (d - n)))] (X, V) → (T);
    call (Has.inj ProductOp.mul) [m, d, k - (k - (d - (d - n)))] (Q, T) → (B);
    run transpose [n, k - (k - (d - (d - n)))] (V, B[m * (k - (k - (d - (d - n))))])
  }

theorem clip (m n : ℕ) : m - (m - n) = min m n := by omega

/-- Exact execution of the small SVD and lift. -/
theorem liftFactors_writes (h : ExactLocal I) (k : ℕ)
    {Q : Matrix (Fin m) (Fin d) ℝ} {X : Matrix (Fin d) (Fin n) ℝ} {c : ℕ}
    (hq : Stored s b 0 Q) (hx : Stored s c 0 X)
    (hb : b < s.store.length) (hc : c < s.store.length) (hz : z < s.store.length)
    (hout : m * retained d n k + retained d n k * n ≤ s.store.len z) :
    Writes .total I τ liftFactors.body (Env.frame [m, d, n, k] [(b, 0), (c, 0), (z, 0)])
      (Store.inBlock z 0 (m * retained d n k + retained d n k * n))
      (fun t => t.pos = s.pos ∧ Factored t z (retained d n k) (Q * truncatedSVD X k)) s := by
  let a := s.store.length
  let r := retained d n k
  let t := thin d n
  have hr : k - (k - (d - (d - n))) = r := by simp [clip, r, retained, thin]
  allocs_preserving [d * t, t, n * t, d * r]
  · simp [IExp.evalList, IExp.eval, clip, t, r, retained, thin]
  · intro _ _ _ he ht
    rcases ht with ⟨pos, U, R, hU, hR, eq⟩
    exact ⟨pos, U, R, (he.readBlock hz _ _).trans hU, (he.readBlock hz _ _).trans hR, eq⟩
  intro u hu hl he
  change u.length = a + 4 at hu
  have h₀ : u.len a = d * t := hl 0 (by simp)
  have h₁ : u.len (a + 1) = t := hl 1 (by simp)
  have h₂ : u.len (a + 2) = n * t := hl 2 (by simp)
  have h₃ : u.len (a + 3) = d * r := hl 3 (by simp)
  change b < a at hb
  change c < a at hc
  change z < a at hz
  refine (svd_writes (z := a) h (hx.extend he hc) rfl rfl rfl (by change c < u.length; omega)
    (by change a + 2 < u.length; omega) h₀.ge h₁.ge h₂.ge).seq_le le_sup_right ?_
  rintro v ev ⟨pv, _, _, hv⟩
  have hV : Stored v (a + 2) 0 (leadingV X k) :=
    Stored.of_get fun i j => hv.get i (Fin.castLE (min_le_right k _) j)
  have hx' := (hx.extend he hc).keep ev (fun _ hh => hc.not_ge hh)
  refine (product_writes (z := a + 3) (w := 0) h hx' hV ?_ rfl rfl ?_ ?_).seq_le
    (Fp.inBlock_le_sup_above (by omega)) ?_
  · exact congrArg (fun i => some [d, n, i]) hr
  · simp [Mem.Live, ev.length_eq, hu]; omega
  · simp [ev.len_eq, h₃, r]
  rintro w ew ⟨pw, hT⟩
  have hq' := ((hq.extend he hb).keep ev (fun _ hh => hb.not_ge hh)).keep ew
    (by simp [Store.inBlock, show b ≠ a + 3 by omega])
  refine (product_writes (z := z) (w := 0) h hq' hT ?_ rfl rfl ?_ ?_).seq_le
    (le_trans (Fp.inBlock_le_inBlock le_rfl (by simp)) le_sup_left) ?_
  · exact congrArg (fun i => some [m, d, i]) hr
  · simp [Mem.Live, ew.length_eq, ev.length_eq, hu]; omega
  · simp [ew.len_eq, ev.len_eq, (he z hz).1]; omega
  rintro y ey ⟨py, hL⟩
  have hV' := (hV.keep ew (by simp [Store.inBlock])).keep ey
    (by simp [Store.inBlock, show a + 2 ≠ z by omega])
  refine ((transpose_writes (z := z) (w := m * r) h hV' (by omega) ?_).in_frame
    ?_ ?_ ?_).mono (le_trans (Fp.inBlock_le_inBlock (Nat.zero_le _) (by simp [r])) le_sup_left) ?_
  · simp [ey.len_eq, ew.len_eq, ev.len_eq, (he z hz).1, r, hout]
  · exact congrArg (fun i => some [n, i]) hr
  · simp [Operand.evalList, Operand.eval, Env.frame, IExp.eval, hr, a]
  · simp [Mem.Live, ey.length_eq, ew.length_eq, ev.length_eq, hu]; omega
  rintro _ ef ⟨pf, hR⟩
  refine ⟨pf.trans (py.trans (pw.trans pv)), Q * (X * leadingV X k), _, ?_, hR, ?_⟩
  · exact ef.keep (Store.readsOnly_readBlock _ _ _ _)
      (Fp.disj_inBlock_of_le (by simp [r])).symm hL
  · rw [Matrix.mul_assoc, mul_leadingV_mul_conjTranspose]

/-- A rank cap certified against all competitors, including when singular values tie. -/
def BestFactors (s : Mem ℝ) (z p k : ℕ) (B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ Y, IsBestRankApprox B k Y ∧ Factored s z p Y

/-- Thin left frame followed by a smaller SVD. No full output matrix is formed. -/
def compress : ProgramR :=
  routine% [m, n, p, k] (F : m * p + p * n) →
      (B : m * (k - (k - ((m - (m - p)) - ((m - (m - p)) - n)))) +
        (k - (k - ((m - (m - p)) - ((m - (m - p)) - n)))) * n) {
    let Q ← alloc (m * (m - (m - p)));
    let S ← alloc (m - (m - p));
    let V ← alloc (p * (m - (m - p)));
    let T ← alloc (m * (m - (m - p)));
    let D ← alloc ((m - (m - p)) * p);
    let X ← alloc ((m - (m - p)) * n);
    call (Has.inj SpectralOp.svd) [m, p] (F) → (Q, S, V);
    run transpose [m, m - (m - p)] (Q, T);
    call (Has.inj ProductOp.mul) [m - (m - p), m, p] (T, F) → (D);
    call (Has.inj ProductOp.mul) [m - (m - p), p, n] (D, F[m * p]) → (X);
    run liftFactors [m, m - (m - p), n, k] (Q, X, B)
  }

/-- Compressing in the frame $\mathsf{svdU}(\mathbf{U})$ is optimal for
the product $\mathbf{U}\mathbf{R}$. -/
theorem best_lift (U : Matrix (Fin m) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) :
    IsBestRankApprox (U * R) k (svdU U * truncatedSVD ((svdU U)ᴴ * U * R) k) := by
  have h := isSVD_svdU_svdV U
  have hQ := h.hasOrthonormalCols_left
  have eq : svdU U * ((svdU U)ᴴ * U) = U := by
    conv_lhs => rhs; rhs; rw [h.eq]
    rw [Matrix.mul_assoc (svdU U) (Matrix.diagonal _), hQ.conjTranspose_mul_cancel_left,
      ← Matrix.mul_assoc]
    exact h.eq.symm
  have hb := isBestRankApprox_lift _ hQ ((svdU U)ᴴ * U * R) k
  rwa [← Matrix.mul_assoc, eq] at hb

/-- Width of the packed output after compression. -/
abbrev capped (m n p k : ℕ) := retained (thin m p) n k

/-- Exact factored truncation with storage for only the requested leading components. -/
theorem compress_writes (h : ExactLocal I) (k : ℕ) {B : Matrix (Fin m) (Fin n) ℝ}
    (hf : Factored s b p B) (hb : b < s.store.length) (hz : z < s.store.length)
    (hc : m * capped m n p k + capped m n p k * n ≤ s.store.len z) :
    Writes .total I τ compress.body (Env.frame [m, n, p, k] [(b, 0), (z, 0)])
      (Store.inBlock z 0 (m * capped m n p k + capped m n p k * n))
      (fun t => t.pos = s.pos ∧ BestFactors t z (capped m n p k) k B) s := by
  rcases hf with ⟨U, R, hU, hR, rfl⟩
  let a := s.store.length
  let t := thin m p
  have ht : m - (m - p) = t := by simp [t, thin, clip]
  allocs_preserving [m * t, t, p * t, m * t, t * p, t * n]
  · simp [IExp.evalList, IExp.eval, ht]
  · intro _ _ _ he hw
    rcases hw with ⟨pos, Y, hY, L, W, hL, hW, eq⟩
    exact ⟨pos, Y, hY, L, W, (he.readBlock hz _ _).trans hL, (he.readBlock hz _ _).trans hW, eq⟩
  intro u hu hl he
  change u.length = a + 6 at hu
  have h₀ : u.len a = m * t := hl 0 (by simp)
  have h₁ : u.len (a + 1) = t := hl 1 (by simp)
  have h₂ : u.len (a + 2) = p * t := hl 2 (by simp)
  have h₃ : u.len (a + 3) = m * t := hl 3 (by simp)
  have h₄ : u.len (a + 4) = t * p := hl 4 (by simp)
  have h₅ : u.len (a + 5) = t * n := hl 5 (by simp)
  change b < a at hb
  change z < a at hz
  refine (svd_writes (z := a) h (hU.extend he hb) rfl rfl rfl (by change b < u.length; omega)
    (by change a + 2 < u.length; omega) h₀.ge h₁.ge h₂.ge).seq_le le_sup_right ?_
  rintro v ev ⟨pv, hQ, _, _⟩
  refine (transpose_writes (z := a + 3) (w := 0) h hQ (by omega) ?_).frame_seq_le ?_
    rfl ?_ (Fp.inBlock_le_sup_above (by omega)) ?_
  · simp [ev.len_eq, h₃, t, thin, mul_comm]
  · exact congrArg (fun i => some [m, i]) ht
  · simp [Mem.Live, ev.length_eq, hu]
  rintro w ew ⟨pw, hT⟩
  have hU' := ((hU.extend he hb).keep ev (fun _ hh => hb.not_ge hh)).keep ew
    (by simp [Store.inBlock, show b ≠ a + 3 by omega])
  refine (product_writes (z := a + 4) (w := 0) h hT hU' ?_ rfl rfl ?_ ?_).seq_le
    (Fp.inBlock_le_sup_above (by omega)) ?_
  · exact congrArg (fun i => some [i, m, p]) ht
  · simp [Mem.Live, ew.length_eq, ev.length_eq, hu]; omega
  · simp [ew.len_eq, ev.len_eq, h₄, t, thin]
  rintro y ey ⟨py, hD⟩
  have hR' := (((hR.extend he hb).keep ev (fun _ hh => hb.not_ge hh)).keep ew
    (by simp [Store.inBlock, show b ≠ a + 3 by omega])).keep ey
    (by simp [Store.inBlock, show b ≠ a + 4 by omega])
  refine (product_writes (z := a + 5) (w := 0) h hD hR' ?_ ?_ rfl ?_ ?_).seq_le
    (Fp.inBlock_le_sup_above (by omega)) ?_
  · exact congrArg (fun i => some [i, p, n]) ht
  · simp [Operand.evalList, Operand.eval, Env.frame, IExp.eval, a]
  · simp [Mem.Live, ey.length_eq, ew.length_eq, ev.length_eq, hu]; omega
  · simp [ey.len_eq, ew.len_eq, ev.len_eq, h₅, t, thin]
  rintro f ef ⟨pf, hX⟩
  have hQ' := ((hQ.keep ew (by simp [Store.inBlock])).keep ey
    (by simp [Store.inBlock])).keep ef (by simp [Store.inBlock])
  refine ((liftFactors_writes (z := z) h k hQ' hX ?_ ?_ ?_ ?_).in_frame ?_ rfl ?_).mono
    le_sup_left ?_
  all_goals try solve |
    simp [Mem.Live, ef.length_eq, ey.length_eq, ew.length_eq, ev.length_eq, hu] <;> omega
  · simpa [ef.len_eq, ey.len_eq, ew.len_eq, ev.len_eq, (he z hz).1, capped, thin] using hc
  · rintro _ _ ⟨pg, hB⟩
    exact ⟨pg.trans (pf.trans (py.trans (pw.trans pv))), _, best_lift U R k, hB⟩

end NLAlib.LowRank.Oracle
