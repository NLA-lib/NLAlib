/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Blas.Trsm
public import NLAlibTools.Fortran.BlasSubstitution
public import NLAlibTools.Fortran.SwapFrame
public import NLAlib.Ops.Frame

/-!
# Represented operands and precise memory effects of triangular substitution

The right-hand sides and stored coefficients can occupy different buffers or disjoint cells
of one buffer. A stored unit diagonal and the unused triangle require no initialized words.

## Main results

* `Inputs.read_rhs` and `Inputs.read_factor` read the two views after a physical RHS overwrite.
* `View.writeRhs_outside` frames every word outside the active right-hand sides.
-/

@[expose] public section

namespace NLAlib.Blas.Trsm

open Ops Fortran.Lu Fortran.Lu.Solve

variable {K : Type} {r : Nat}

/-- The triangular factor selected by a BLAS mode. -/
def Mode.kind : Mode → TriKind
  | .lower => .lower
  | .upper => .upper
  | .upperTrans => .upperTrans
  | .lowerTrans => .lowerTrans

/-- The stored coefficient footprint for one mode, in the original matrix orientation. -/
def Mode.stored (k : Mode) (i j : Nat) : Prop :=
  match k with
  | .lower | .lowerTrans => j < i
  | .upper | .upperTrans => i ≤ j

/-- A codec decodes a represented scalar word from its actual address in every memory. -/
def Codec.ReadsEncoded (w : Codec K ℚ) : Prop :=
  ∀ (μ : Mem K) (p : Nat × Nat) (z : ℚ), μ.store.get p.1 p.2 = some (w.encode z) →
    w.read μ p = some z

/-- Physical column-major address relative to a matrix base. -/
def cell (p : Nat × Nat) (ld i j : Nat) : Nat × Nat := (p.1, p.2 + (j * ld + i))

/-- Admission of the two represented operands. Strides keep their columns separate, and
every coefficient read is disjoint from every RHS write. Empty shapes are allowed. -/
structure Inputs (w : Codec K ℚ) (k : Mode) (v : View) (μ : Mem K)
    (P : Rect v.order v.order) (B : Rect v.order r) : Prop where
  /-- Coefficient columns have enough room for the order of the triangle. -/
  lda : v.order ≤ v.lda
  /-- RHS columns have enough room for all solution rows. -/
  ldb : v.order ≤ v.ldb
  /-- A nonempty collection of RHS columns needs only the stored coefficient triangle. -/
  factor (i j : Fin v.order) : r ≠ 0 → k.stored i j →
    μ.store.get v.a.1 (cell v.a v.lda i j).2 = some (w.encode (P i j))
  /-- Every active original RHS word is initialized. -/
  rhs (i : Fin v.order) (j : Fin r) :
    μ.store.get v.b.1 (cell v.b v.ldb i j).2 = some (w.encode (B i j))
  /-- The stored coefficient cells cannot be overwritten by the RHS. -/
  separate (i j a : Fin v.order) (b : Fin r) : k.stored i j →
    cell v.a v.lda i j ≠ cell v.b v.ldb a b

/-- Replace exactly the active right-hand sides by encoded result words in the caller's
original store. Padding, other buffers, the shape and the tape position are preserved. -/
def View.writeRhs (v : View) (w : Codec K ℚ) (μ : Mem K) (X : Rect v.order r) : Mem K :=
  {μ with store := μ.store.modify v.b.1 fun buf => buf.mapIdx fun off old =>
    let q := off - v.b.2
    if h : v.b.2 ≤ off ∧ q % v.ldb < v.order ∧ q / v.ldb < r then
      some (w.encode (X ⟨_,h.2.1⟩ ⟨_,h.2.2⟩)) else old}

/-- The overwrite retains every buffer capacity. -/
theorem View.writeRhs_shape (v : View) (w : Codec K ℚ) (μ : Mem K) (X : Rect v.order r) :
    (v.writeRhs w μ X).store.shape = μ.store.shape := by
  apply List.ext_getElem?
  intro b
  simp only [writeRhs, Store.shape, List.getElem?_map, List.getElem?_modify]
  split <;> cases μ.store[b]? <;> simp

private theorem offset (v : View) (hld : v.order ≤ v.ldb) (i : Fin v.order) (j : Nat) :
    (j*v.ldb+i.val) % v.ldb = i.val ∧ (j*v.ldb+i.val) / v.ldb = j := by
  have hi := i.isLt.trans_le hld
  have hpos : 0 < v.ldb := by omega
  simp [Nat.add_comm (j*v.ldb), Nat.add_mul_div_right, Nat.add_mul_mod_self_right,
    Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, hpos]

private theorem recover (v : View) {b i : Nat} (hb : b = v.b.1) (hi : v.b.2 ≤ i) :
    cell v.b v.ldb ((i-v.b.2) % v.ldb) ((i-v.b.2) / v.ldb) = (b,i) := by
  have h := Nat.mod_add_div (i-v.b.2) v.ldb
  rw [mul_comm] at h
  exact Prod.ext hb.symm (by dsimp [cell]; omega)

/-- A word outside the physical solution rectangle keeps its entire old value. -/
theorem View.writeRhs_outside (v : View) (w : Codec K ℚ) (μ : Mem K) (X : Rect v.order r)
    (p : Nat × Nat) (h : ∀ (i : Fin v.order) (j : Fin r), cell v.b v.ldb i j ≠ p) :
    (v.writeRhs w μ X).store.get p.1 p.2 = μ.store.get p.1 p.2 := by
  rcases p with ⟨b,i⟩
  by_cases hb : v.b.1 = b
  · subst b
    have hf : ¬ (v.b.2 ≤ i ∧ (i-v.b.2) % v.ldb < v.order ∧ (i-v.b.2) / v.ldb < r) := by
      intro hh
      exact h ⟨_,hh.2.1⟩ ⟨_,hh.2.2⟩ (recover v rfl hh.1)
    simp only [writeRhs,Store.get,List.getElem?_modify]
    cases μ.store[v.b.1]? with
    | none => rfl
    | some buf => simp [hf]
  · simp [writeRhs,Store.get,hb]

variable {w : Codec K ℚ} {k : Mode} {v : View} {μ : Mem K} {P : Rect v.order v.order}
  {B : Rect v.order r}

/-- Read a represented solution entry at the original stride and base. -/
theorem Inputs.read_rhs (h : Inputs w k v μ P B) (X : Rect v.order r)
    (i : Fin v.order) (j : Fin r) :
    (v.writeRhs w μ X).store.get v.b.1 (cell v.b v.ldb i j).2 = some (w.encode (X i j)) := by
  have hi := h.rhs i j
  simp only [Store.get,cell] at hi
  simp only [View.writeRhs,Store.get,cell,List.getElem?_modify]
  cases hs : μ.store[v.b.1]? with
  | none => simp [hs] at hi
  | some buf =>
    cases he : buf[v.b.2 + (j.val*v.ldb+i.val)]? <;>
      simp [hs,he] at hi ⊢
    simp [Nat.mod_eq_of_lt (i.isLt.trans_le h.ldb), (offset v h.ldb i j).2]

/-- Reading a stored coefficient after a solution overwrite returns its original word. -/
theorem Inputs.read_factor (h : Inputs w k v μ P B) (X : Rect v.order r)
    (i j : Fin v.order) (hr : r ≠ 0) (hs : k.stored i j) :
    (v.writeRhs w μ X).store.get v.a.1 (cell v.a v.lda i j).2 = some (w.encode (P i j)) := by
  exact (v.writeRhs_outside w μ X (cell v.a v.lda i j)
    (fun a b => (h.separate i j a b hs).symm)).trans (h.factor i j hr hs)

private theorem compare_images {X Y : Rect v.order r} (h : Inputs w k v μ P B)
    {ν : Mem K} (hp : ν.pos = μ.pos) (hs : ν.store.shape = μ.store.shape)
    (ha : ∀ (i : Fin v.order) (j : Fin r), ν.store.get v.b.1 (cell v.b v.ldb i j).2 =
      some (w.encode (Y i j)))
    (hf : ∀ p : Nat × Nat, (∀ (i : Fin v.order) (j : Fin r), cell v.b v.ldb i j ≠ p) →
      ν.store.get p.1 p.2 = (v.writeRhs w μ X).store.get p.1 p.2) :
    ν = v.writeRhs w μ Y := by
  have he : ν.store = (v.writeRhs w μ Y).store := by
    apply Store.ext_get (hs.trans (v.writeRhs_shape w μ Y).symm)
    intro b i
    by_cases hh : ∃ (a : Fin v.order) (c : Fin r), cell v.b v.ldb a c = (b,i)
    · obtain ⟨a,c,he⟩ := hh
      cases he
      exact (ha a c).trans (h.read_rhs Y a c).symm
    · have ho (a : Fin v.order) (c : Fin r) : cell v.b v.ldb a c ≠ (b,i) :=
        fun he => hh ⟨a,c,he⟩
      exact (hf (b,i) ho).trans ((v.writeRhs_outside w μ X (b,i) ho).trans
        (v.writeRhs_outside w μ Y (b,i) ho).symm)
  cases ν
  cases hν : v.writeRhs w μ Y
  congr
  · exact he.trans (congrArg Mem.store hν)
  · exact hp.trans (congrArg Mem.pos hν)

/-- Encoding the initial right-hand sides recovers the original, unmodified memory. -/
theorem Inputs.writeRhs_self (h : Inputs w k v μ P B) : v.writeRhs w μ B = μ := by
  symm
  exact compare_images (X := B) h rfl rfl h.rhs
    (fun p ho => (v.writeRhs_outside w μ B p ho).symm)

/-- Writing a single active solution word implements exactly a one-entry matrix update. -/
theorem Inputs.write_entry (h : Inputs w k v μ P B) (X : Rect v.order r)
    (a : Fin v.order) (c : Fin r) (y : ℚ) :
    (v.writeRhs w μ X).write (cell v.b v.ldb a c) [w.encode y] =
      some (v.writeRhs w μ (Fortran.RowSwaps.entry X a c y)) := by
  let cur := v.writeRhs w μ X
  let p := cell v.b v.ldb a c
  have fit : p.2 < cur.store.len p.1 := Store.lt_len_of_get (h.read_rhs X a c)
  rw [Mem.write_eq_some]
  · rw [Mem.updBlock_singleton]
    apply congrArg some
    apply compare_images (X := X) (ν := cur.upd p (w.encode y)) h rfl
      ((Store.shape_upd ..).trans (v.writeRhs_shape w μ X))
    · intro i j
      by_cases ha : i = a ∧ j = c
      · obtain ⟨hi,hj⟩ := ha
        subst i
        subst j
        simpa [Fortran.RowSwaps.entry,p,cell] using Store.get_upd_self fit (w.encode y)
      · have he : (cell v.b v.ldb i j).2 ≠ p.2 := by
          intro he
          have hh : j.val*v.ldb+i.val = c.val*v.ldb+a.val := Nat.add_left_cancel he
          have hi := congrArg (· % v.ldb) hh
          have hj := congrArg (· / v.ldb) hh
          simp only [(offset v h.ldb i j).1,(offset v h.ldb a c).1] at hi
          simp only [(offset v h.ldb i j).2,(offset v h.ldb a c).2] at hj
          exact ha ⟨Fin.ext hi,Fin.ext hj⟩
        rw [show (cur.upd p (w.encode y)).store.get _ _ = cur.store.get _ _ from
          Store.get_upd_of_ne (Or.inr he) _]
        simpa [Fortran.RowSwaps.entry,ha] using h.read_rhs X i j
    · intro q ho
      have he := ho a c
      exact Store.get_upd_of_ne (by
        by_contra! bad
        exact he (Prod.ext bad.1.symm bad.2.symm)) _
  · exact fit

end NLAlib.Blas.Trsm
