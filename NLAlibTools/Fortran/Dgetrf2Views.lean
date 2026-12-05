/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Dgetrf2Bind

/-!
# The four strided blocks of a recursive DGETRF2 panel

The first call changes only the upper right block. Reading the following three GEMM operands
therefore recovers the original lower left block, the newly solved upper right block, and the
original trailing block from the same allocation.

## Main results

* `PanelInputs.after_solve` reads all three operands of the trailing update.
-/

@[expose] public section

namespace NLAlib.Fortran.Dgetrf2Panel

open Ops Lu NLAlib.Blas

/-- A logical submatrix of the parent, retaining the original leading dimension. -/
def blockAt (L : MatLayout) (row col rows cols : Nat) : MatLayout :=
  ⟨L.buf,L.cell row col,rows,cols,L.ld⟩

/-- The four logical blocks at entry to the imported pair. The pivoted leading block
is packed; its strict lower triangle supplies the unit lower factor. -/
structure Blocks (L : MatLayout) where
  /-- Packed leading factor. -/
  factor : Rect (width L) (width L)
  /-- Unsolved horizontal panel. -/
  rhs : Rect (width L) (L.cols - width L)
  /-- Multipliers below the diagonal panel. -/
  left : Rect (L.rows - width L) (width L)
  /-- Uncorrected trailing block. -/
  trailing : Rect (L.rows - width L) (L.cols - width L)

/-- Finite matrix words at exactly the active addresses of a strided block. -/
def Represents (μ : Mem ℚ) (D : MatLayout) (X : Rect D.rows D.cols) : Prop :=
  ∀ (i : Fin D.rows) (j : Fin D.cols), μ.store.get D.buf (D.cell i j) = some (X i j)

/-- Column-major packed words of a finite submatrix. -/
def words {m n : Nat} (X : Rect m n) : List ℚ := (EntryCodec.scalar ℚ).packFinMatrix X

/-- Individual cell reads imply a complete rectangular read, including empty blocks. -/
theorem Represents.read {μ : Mem ℚ} {D : MatLayout} {X : Rect D.rows D.cols}
    (h : Represents μ D X) :
    μ.store.readView D.buf D.off ⟨D.rows,some (D.cols,D.ld)⟩ = some (words X) := by
  let f (i j : Nat) := if h : i < D.rows ∧ j < D.cols then X ⟨i,h.1⟩ ⟨j,h.2⟩ else 0
  have hs : μ.store.HoldsMat D f := fun i hi j hj => by simpa [f,hi,hj] using h ⟨i,hi⟩ ⟨j,hj⟩
  have he : (Matrix.of fun (i : Fin D.rows) (j : Fin D.cols) => f i j) = X := by
    ext i j
    simp [f]
  rw [hs.readView, ← (EntryCodec.scalar ℚ).packFinMatrix_eq_packMatrix, he]
  rfl

/-- The original storage admits all three source operands. The leading triangular call
needs only the stored lower triangle, even though the same panel can hold a packed upper
factor. All four views share one handle and may start at a nonzero offset. -/
structure PanelInputs (L : MatLayout) (μ : Mem ℚ) (B : Blocks L) : Prop where
  /-- Valid physical leading dimension. -/
  stride : L.Valid
  /-- The original backing allocation exists. -/
  live : L.buf < μ.store.length
  /-- Any stored strict lower triangular word. -/
  factor (i j : Fin (width L)) : j < i → μ.store.get L.buf (L.cell i j) = some (B.factor i j)
  /-- The upper right block in physical storage. -/
  rhs : Represents μ (blockAt L 0 (width L) (width L) (L.cols - width L)) B.rhs
  /-- The lower left block in physical storage. -/
  left : Represents μ (blockAt L (width L) 0 (L.rows - width L) (width L)) B.left
  /-- The trailing block in physical storage. -/
  trailing : Represents μ (blockAt L (width L) (width L) (L.rows - width L)
    (L.cols - width L)) B.trailing

private theorem width_le_rows (L : MatLayout) : width L ≤ L.rows :=
  (Nat.div_le_self ..).trans (min_le_left ..)

private theorem eq_cell {L : MatLayout} {i j a b : Nat} (hi : i < L.ld) (ha : a < L.ld)
    (he : L.cell i j = L.cell a b) : i = a ∧ j = b := by
  have h : j*L.ld+i = b*L.ld+a := Nat.add_left_cancel
    (by simpa only [MatLayout.cell, Nat.add_assoc] using he : L.off+(j*L.ld+i)=L.off+(b*L.ld+a))
  exact ⟨by simpa only [Idx.mod_add hi, Idx.mod_add ha] using congrArg (· % L.ld) h,
    by simpa only [Idx.div_add hi, Idx.div_add ha] using congrArg (· / L.ld) h⟩

private theorem block_buf (L : MatLayout) (a b c d : Nat) : (blockAt L a b c d).buf = L.buf := rfl

private theorem cell_shift (L : MatLayout) (row col m n i j : Nat) :
    (blockAt L row col m n).cell i j = L.cell (row+i) (col+j) := by
  simp only [blockAt, MatLayout.cell, Nat.add_mul]
  omega

/-- Take the four logical blocks of a matrix which already occupies the caller layout. -/
def Blocks.of_matrix (L : MatLayout) (A : Nat → Nat → ℚ) : Blocks L where
  factor := fun i j => A i j
  rhs := fun i j => A i (width L + j)
  left := fun i j => A (width L + i) j
  trailing := fun i j => A (width L + i) (width L + j)

/-- A represented ordinary matrix supplies every view of the single-buffer fragment. -/
theorem PanelInputs.of_matrix {L : MatLayout} {A : Nat → Nat → ℚ} {μ : Mem ℚ}
    (h : μ.store.HoldsMat L A) (hd : L.Valid) (hl : L.buf < μ.store.length) :
    PanelInputs L μ (Blocks.of_matrix L A) := by
  have hr := width_le_rows L
  have hc : width L ≤ L.cols := (Nat.div_le_self ..).trans (min_le_right ..)
  refine ⟨hd,hl,fun i j _ => h i (i.isLt.trans_le hr) j (j.isLt.trans_le hc),?_,?_,?_⟩
  · intro i j
    have hi : i.val < width L := i.isLt
    have hj : j.val < L.cols - width L := j.isLt
    simpa only [cell_shift,block_buf,Nat.zero_add,Blocks.of_matrix] using
      h i (hi.trans_le hr) (width L+j) (by omega)
  · intro i j
    have hi : i.val < L.rows - width L := i.isLt
    have hj : j.val < width L := j.isLt
    simpa only [cell_shift,block_buf,Nat.zero_add,Blocks.of_matrix] using
      h (width L+i) (by omega) j (hj.trans_le hc)
  · intro i j
    have hi : i.val < L.rows - width L := i.isLt
    have hj : j.val < L.cols - width L := j.isLt
    simpa only [cell_shift,block_buf,Blocks.of_matrix] using
      h (width L+i) (by omega) (width L+j) (by omega)

private theorem rhs_cell (L : MatLayout) (i j : Nat) :
    Trsm.cell (triangle L).b (triangle L).ldb i j = (L.buf,L.cell i (width L+j)) := by
  simp [Trsm.cell,triangle,MatLayout.cell,Nat.add_mul,Nat.add_assoc]

variable {L : MatLayout} {μ : Mem ℚ} {B : Blocks L}

/-- The input facts of the triangular kernel follow from the blocks of this single layout. -/
theorem PanelInputs.solve_inputs (h : PanelInputs L μ B) :
    Trsm.Inputs codec .lower (triangle L) μ B.factor B.rhs := by
  have hp := (width_le_rows L).trans h.stride
  refine ⟨hp,hp,?_,?_,?_⟩
  · intro i j _ hs
    simpa [triangle,Trsm.cell,MatLayout.cell,codec,Nat.add_assoc] using h.factor i j hs
  · intro i j
    simpa [rhs_cell,cell_shift,blockAt,codec,triangle,Trsm.cell,MatLayout.cell,Nat.add_assoc]
      using h.rhs i j
  · intro i j a b _ he
    have he' : L.cell i j = L.cell a (width L+b) := by
      simpa [rhs_cell,triangle,Trsm.cell,MatLayout.cell,Nat.add_mul,Nat.add_assoc]
        using congrArg Prod.snd he
    have hh := (eq_cell (i.isLt.trans_le hp) (a.isLt.trans_le hp) he').2
    have hj := j.isLt
    change j.val < width L at hj
    omega

/-- The actual memory immediately following triangular substitution. -/
def solved (L : MatLayout) (μ : Mem ℚ) (X : Rect (width L) (L.cols - width L)) : Mem ℚ :=
  (triangle L).writeRhs codec μ X

private theorem bottom_unchanged (h : PanelInputs L μ B)
    (X : Rect (width L) (L.cols - width L)) (i : Fin (L.rows - width L)) (j : Nat) :
    (solved L μ X).store.get L.buf (L.cell (width L+i) j) =
      μ.store.get L.buf (L.cell (width L+i) j) := by
  apply (triangle L).writeRhs_outside codec μ X (L.buf,L.cell (width L+i) j)
  intro a b he
  rw [rhs_cell] at he
  have hp := width_le_rows L
  have hi := i.isLt
  have ha := a.isLt
  change a.val < width L at ha
  have hld := h.stride
  change L.rows ≤ L.ld at hld
  have hrow := (eq_cell (ha.trans_le (hp.trans hld))
    (show width L+i < L.ld by omega) (Prod.mk.inj he).2).1
  omega

/-- Physical handoff to GEMM: the upper right factor is read from its computed words, and
both bottom blocks retain all of their original entries. -/
theorem PanelInputs.after_solve (h : PanelInputs L μ B)
    (X : Rect (width L) (L.cols - width L)) :
    let ν := solved L μ X
    Represents ν (blockAt L (width L) 0 (L.rows - width L) (width L)) B.left ∧
    Represents ν (blockAt L 0 (width L) (width L) (L.cols - width L)) X ∧
    Represents ν (blockAt L (width L) (width L) (L.rows - width L) (L.cols - width L))
      B.trailing := by
  refine ⟨fun i j => ?_,fun i j => ?_,fun i j => ?_⟩
  · rw [cell_shift]
    exact (bottom_unchanged h X i (0+j)).trans (by
      simpa only [cell_shift, block_buf] using h.left i j)
  · have he := h.solve_inputs.read_rhs X i j
    simpa [solved,blockAt,triangle,Trsm.cell,MatLayout.cell,codec,Nat.add_assoc] using he
  · rw [cell_shift]
    exact (bottom_unchanged h X i (width L+j)).trans (by
      simpa only [cell_shift, block_buf] using h.trailing i j)

/-- Word footprint of the two panel writes; this includes no padding or exterior cells. -/
def changed (L : MatLayout) : Fp :=
  (blockAt L 0 (width L) (width L) (L.cols - width L)).fp ⊔
    (blockAt L (width L) (width L) (L.rows - width L) (L.cols - width L)).fp

/-- The rectangular BLAS frame describes exactly the cells of a scalar matrix layout. -/
theorem view_le_fp (D : MatLayout) :
    Fp.inView D.buf D.off ⟨D.rows,some (D.cols,D.ld)⟩ ≤ D.fp := by
  intro b x hx
  obtain ⟨hb,q,hq,he⟩ := Fp.inView_apply.mp hx
  change q < D.cols * D.rows at hq
  have hr : 0 < D.rows := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hq
  refine ⟨hb,q%D.rows,Nat.mod_lt _ hr,q/D.rows,(Nat.div_lt_iff_lt_mul hr).mpr hq,?_⟩
  simpa only [View.offset_runs,MatLayout.cell,Nat.add_assoc,Nat.mul_comm] using he

/-- The composition retains the computed upper-right block after updating the trailing
rectangle and changes no other words outside the two right-hand rectangles. -/
theorem PanelInputs.final_frame (h : PanelInputs L μ B)
    (X : Rect (width L) (L.cols - width L)) {out : Mem ℚ}
    (hf : (solved L μ X).store.EqOff
      (blockAt L (width L) (width L) (L.rows - width L) (L.cols - width L)).fp out.store) :
    μ.store.EqOff (changed L) out.store ∧
      Represents out (blockAt L 0 (width L) (width L) (L.cols - width L)) X := by
  have ht := (h.after_solve X).2.1
  have hfr : μ.store.EqOff (changed L) (solved L μ X).store := by
    refine ⟨(triangle L).writeRhs_shape codec μ X,fun b x hx => ?_⟩
    apply (triangle L).writeRhs_outside codec μ X (b,x)
    intro i j he
    rw [rhs_cell] at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    apply hx
    exact Or.inl ⟨rfl,i,i.isLt,j,j.isLt,by rw [cell_shift,Nat.zero_add]⟩
  refine ⟨hfr.trans (hf.mono fun _ _ => Or.inr),fun i j => ?_⟩
  rw [hf.get_eq]
  · exact ht i j
  · rintro ⟨_,a,ha,b,_,he⟩
    rw [cell_shift,cell_shift,Nat.zero_add] at he
    have hi := i.isLt
    have hp := width_le_rows L
    change i.val < width L at hi
    change a < L.rows - width L at ha
    have hd : L.rows ≤ L.ld := h.stride
    have hh := (eq_cell (hi.trans_le (hp.trans hd))
      (show width L+a < L.ld by omega) he).1
    omega

end NLAlib.Fortran.Dgetrf2Panel
