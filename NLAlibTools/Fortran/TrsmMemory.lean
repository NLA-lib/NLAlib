/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Blas.Trsm
public import NLAlibTools.Fortran.BlasSubstitution
public import NLAlibTools.Fortran.SolveBackend

/-!
# In-place BLAS triangular substitution on column-major views

The four left-sided, unit-multiplier calls in DGETRS share an implementation that works a
column of the right-hand side at a time. Each row accumulates its rounded subtractions in a
scalar register, then writes one physical word. A transposed system exchanges the coefficient
indices. The two unit-triangular calls perform no diagonal load or division.

## Main results

* `trsm_physical_call_of_triangle` identifies the complete returned memory while allowing
  arbitrary contents in the unstored triangle and on an implicit diagonal.
* `trsm_physical_calls` links this arithmetic implementation to all four generated call sites.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu.Solve

open Ops LuRuntime TriangularSolve
open Simple (unitDiag row row_lt row_row coeff column rowValue states action)

variable {n r : Nat}

namespace Trsm

/-- Select the BLAS mode for one generated call. -/
def mode : TriKind → Blas.Trsm.Mode
  | .lower => .lower
  | .upper => .upper
  | .lowerTrans => .lowerTrans
  | .upperTrans => .upperTrans

/-- The two column-major views passed to the BLAS core. -/
def view (x : Call n r) : Blas.Trsm.View :=
  ⟨n, (3,x.offA), x.lda, (6,x.offB), x.ldb⟩

/-- Read and write finite real words in the Fortran execution model. -/
def words : Blas.Trsm.Codec Value ℚ := ⟨getReal, Value.real⟩

private theorem mode_unit (k : TriKind) : (mode k).unit = unitDiag k := by cases k <;> rfl

private theorem mode_row (k : TriKind) (i : Nat) : (mode k).row n i = row k n i := by
  cases k <;> rfl

private abbrev coefficientAddress (x : Call n r) (k : TriKind) :=
  Blas.Trsm.coefficientAddress (view x) (mode k)

private abbrev rhsAddress (x : Call n r) (k : TriKind) :=
  Blas.Trsm.rhsAddress (view x) (mode k)

private abbrev solveRows (M : Machine ℚ) (k : TriKind) (x : Call n r) :=
  Blas.Trsm.solveRows M words (mode k) (view x)

/-- Run the BLAS kernel with the coefficient and RHS views in the caller's ABI. -/
def solveColumns (M : Machine ℚ) (k : TriKind) (x : Call n r) :=
  Blas.Trsm.solveColumns M words (mode k) (view x)

/-- Raw initialized coefficient addresses required by one triangular pass.
The transposed and ordinary modes read the same stored triangle. -/
def ReadsTriangle (x : Call n r) (k : TriKind) (P : Rect n n) : Prop :=
  ∀ i j : Fin n, (match k with
    | .lower | .lowerTrans => j < i
    | .upper | .upperTrans => i ≤ j) →
    (x.aStore[x.offA + (j.val * x.lda + i.val)]?).join = some (.real (P i j))

private def inColumn (k : TriKind) (B : Rect n r) (c : Fin r) (W : Nat → ℚ) :
    Rect n r := fun i j => if j = c then W (row k n i.val) else B i j

private theorem read_base (x : Call n r) (B : Rect n r) (i j : Fin n) (y : ℚ)
    (h : (x.aStore[x.offA + (j.val * x.lda + i.val)]?).join = some (.real y)) :
    getReal (x.ready B) (3, x.offA + (j.val * x.lda + i.val)) = some y := by
  have h' : (x.ready B).store.get 3 (x.offA + (j.val * x.lda + i.val)) = _ := h
  simp [getReal, h']

private theorem coefficient_read {x : Call n r} {k : TriKind} {P : Rect n n}
    (hp : ReadsTriangle x k P) (B : Rect n r) {i j : Nat} (hi : i < n)
    (hj : j < i ∨ (j = i ∧ unitDiag k = false)) :
    getReal (x.ready B) (coefficientAddress x k i j) =
      some (coeff k (k.factor P) i j) := by
  have hjn : j < n := by rcases hj with h|⟨h,-⟩ <;> omega
  let a : Fin n := ⟨i, hi⟩
  let b : Fin n := ⟨j, hjn⟩
  cases k with
  | lower =>
    have hl : b < a := by simpa [b, a, unitDiag] using hj
    simpa [coefficientAddress,Blas.Trsm.coefficientAddress,Blas.Trsm.Mode.row,
      view,mode,row,coeff,TriKind.factor,lower,hi,hjn,hl,b,a] using
      (read_base x B a b _ (hp a b hl))
  | upperTrans =>
    have hl : b ≤ a := by change j ≤ i; rcases hj with h|⟨h,-⟩ <;> omega
    simpa [coefficientAddress,Blas.Trsm.coefficientAddress,Blas.Trsm.Mode.row,
      view,mode,row,coeff,TriKind.factor,upper,hi,hjn,hl,b,a] using
      (read_base x B b a _ (hp b a hl))
  | upper =>
    let a' : Fin n := ⟨n-1-i, by omega⟩
    let b' : Fin n := ⟨n-1-j, by omega⟩
    have hl : a' ≤ b' := by change n-1-i ≤ n-1-j; rcases hj with h|⟨h,-⟩ <;> omega
    simpa [coefficientAddress,Blas.Trsm.coefficientAddress,Blas.Trsm.Mode.row,
      view,mode,row,coeff,TriKind.factor,upper,hi,hjn,hl,a',b'] using
      (read_base x B a' b' _ (hp a' b' hl))
  | lowerTrans =>
    let a' : Fin n := ⟨n-1-i, by omega⟩
    let b' : Fin n := ⟨n-1-j, by omega⟩
    have hj' : j < i := by simpa [unitDiag] using hj
    have hl : a' < b' := by change n-1-i < n-1-j; omega
    simpa [coefficientAddress,Blas.Trsm.coefficientAddress,Blas.Trsm.Mode.row,
      view,mode,row,coeff,TriKind.factor,lower,hi,hjn,hl,a',b'] using
      (read_base x B b' a' _ (hp b' a' hl))

private def rhsView (x : Call n r) : RowSwaps.View n r :=
  ⟨x.ldb, x.offB, x.bStore, x.hldb, x.hb⟩

private theorem rhs_read (x : Call n r) (k : TriKind) (B : Rect n r) (c : Fin r)
    (W : Nat → ℚ) {i : Nat} (hi : i < n) :
    getReal (x.ready (inColumn k B c W)) (rhsAddress x k c.val i) = some (W i) := by
  let a : Fin n := ⟨_, row_lt k hi⟩
  have hv : (x.ready (inColumn k B c W)).store.get 6 (x.offB + (c.val * x.ldb + a.val)) =
      some (.real (inColumn k B c W a c)) := (rhsView x).read_image _ a c
  have ha : row k n a.val = i := row_row k hi
  simp only [inColumn, if_true, ha] at hv
  simp [rhsAddress,Blas.Trsm.rhsAddress,view,mode_row,getReal,
    show row k n i = a.val from rfl,hv]

private theorem write_rhs (x : Call n r) (B : Rect n r) (a : Fin n) (c : Fin r) (y : ℚ) :
    (x.ready B).write (6, x.offB + (c.val * x.ldb + a.val)) [.real y] =
      some (x.ready (RowSwaps.entry B a c y)) := by
  rw [Mem.write_eq_some]
  · rw [Mem.updBlock_singleton]
    exact congrArg (fun buf => some (x.scope buf (some (.int 0)) (some x.normal) true))
      ((rhsView x).set_image B a c y)
  · change x.offB + (c.val*x.ldb+a.val) + 1 ≤ ((rhsView x).image B).length
    rw [RowSwaps.View.image_length]
    exact x.hb a c

private theorem updated_column (k : TriKind) (B : Rect n r) (c : Fin r) (W : Nat → ℚ)
    {i : Nat} (hi : i < n) (y : ℚ) :
    RowSwaps.entry (inColumn k B c W) ⟨_, row_lt k hi⟩ c y =
      inColumn k B c (Function.update W i y) := by
  ext a b
  by_cases hb : b = c
  · subst b
    have hh : a = ⟨_, row_lt k hi⟩ ↔ row k n a.val = i := by
      constructor
      · rintro rfl
        exact row_row k hi
      · intro h
        apply Fin.ext
        change a.val = row k n i
        rw [← h, row_row k a.isLt]
    simp [RowSwaps.entry,inColumn,hh,Function.update_apply]
  · simp [RowSwaps.entry,inColumn,hb]

private theorem accumulate_eq (M : Machine ℚ) (a b : Nat → Option ℚ) (A B : Nat → ℚ)
    (s : ℚ) (i : Nat) (ha : ∀ j < i, a j = some (A j)) (hb : ∀ j < i, b j = some (B j)) :
    Blas.Trsm.accumulate M a b s i = some (mulSubWord M A B s i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp [Blas.Trsm.accumulate,mulSubWord,
      ih (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega)),
      ha i (by omega), hb i (by omega)]

private theorem row_step (M : Machine ℚ) {k : TriKind} {x : Call n r} {P : Rect n n}
    (hp : ReadsTriangle x k P) (B : Rect n r) (c : Fin r) (W : Nat → ℚ) {i : Nat}
    (hi : i < n) :
    Blas.Trsm.solveRow M words (mode k) (view x) c.val i (x.ready (inColumn k B c W)) =
      some (x.ready (inColumn k B c
        (Function.update W i (rowValue M (unitDiag k) (coeff k (k.factor P)) W i)))) := by
  let A := coeff k (k.factor P)
  let μ := x.ready (inColumn k B c W)
  let z := mulSubWord M (A i) W (W i) i
  have hacc : Blas.Trsm.accumulate M (fun j => getReal μ (coefficientAddress x k i j))
      (fun j => getReal μ (rhsAddress x k c.val j)) (W i) i = some z :=
    accumulate_eq M _ _ (A i) W (W i) i
      (fun _ hj => coefficient_read hp _ hi (Or.inl hj))
      (fun _ hj => rhs_read x k B c W (lt_trans hj hi))
  have hr := rhs_read x k B c W hi
  change getReal μ _ = _ at hr
  let writeCell := fun (y : ℚ) => write_rhs x (inColumn k B c W) ⟨_, row_lt k hi⟩ c y
  have hw (y : ℚ) : μ.write (rhsAddress x k c.val i) [.real y] =
      some (x.ready (inColumn k B c (Function.update W i y))) := by
    rw [← updated_column k B c W hi y]
    simpa only [rhsAddress,Blas.Trsm.rhsAddress,view,mode_row] using writeCell y
  change Blas.Trsm.solveRow M words (mode k) (view x) c.val i μ = _
  cases hunit : unitDiag k with
  | false =>
    have hd : getReal μ (coefficientAddress x k i i) = some (A i i) :=
      coefficient_read hp _ hi (Or.inr ⟨rfl,hunit⟩)
    simp [Blas.Trsm.solveRow,words,mode_unit,hunit,hr,hacc,hd,hw,rowValue,z,A]
  | true => simp [Blas.Trsm.solveRow,words,mode_unit,hunit,hr,hacc,hw,rowValue,z,A]

private theorem rows_run (M : Machine ℚ) {k : TriKind} {x : Call n r} {P : Rect n n}
    (hp : ReadsTriangle x k P) (B : Rect n r) (c : Fin r) (b : Nat → ℚ)
    (s : Nat) (hs : s ≤ n) :
    solveRows M k x c.val (x.ready (inColumn k B c b)) s =
      some (x.ready (inColumn k B c (states M (unitDiag k) (coeff k (k.factor P)) b s))) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    unfold solveRows at ih ⊢
    rw [Blas.Trsm.solveRows, ih (by omega)]
    exact row_step M hp B c _ (by omega)

private def finishedColumns (B X : Rect n r) (s : Nat) : Rect n r :=
  fun i j => if j.val < s then X i j else B i j

private theorem columns_run (M : Machine ℚ) {k : TriKind} {x : Call n r} {P : Rect n n}
    (hp : ReadsTriangle x k P) (B : Rect n r) (c : Nat) (hc : c ≤ r) :
    solveColumns M k x (x.ready B) c =
      some (x.ready (finishedColumns B (action M k (k.factor P) B) c)) := by
  let X := action M k (k.factor P) B
  induction c with
  | zero =>
    change some (x.ready B) = some (x.ready (finishedColumns B X 0))
    have hzero : finishedColumns B X 0 = B := by ext i j; simp [finishedColumns]
    rw [hzero]
  | succ c ih =>
    let j : Fin r := ⟨c, by omega⟩
    let old := finishedColumns B X c
    have hstart : inColumn k old j (column k B j) = old := by
      ext a b
      by_cases e : b = j
      · subst b
        simp [inColumn,column,row_lt k a.isLt,row_row k a.isLt,old,finishedColumns,j]
      · simp [inColumn,e]
    have hend : inColumn k old j
        (states M (unitDiag k) (coeff k (k.factor P)) (column k B j) n) =
        finishedColumns B X (c+1) := by
      ext a b
      by_cases e : b = j
      · subst b
        simp [inColumn,finishedColumns, X,action,j]
      · have hne : b.val ≠ c := fun h => e (Fin.ext h)
        have hcmp : b.val < c + 1 ↔ b.val < c := by omega
        simp [inColumn,old,finishedColumns,e,hcmp]
    have hs := rows_run M hp old j (column k B j) n le_rfl
    rw [hstart,hend] at hs
    unfold solveColumns at ih ⊢
    rw [Blas.Trsm.solveColumns, ih (by omega)]
    exact hs

/-- Execute all active words of the scalar solver from the physical matrix and RHS views. -/
theorem run_of_triangle (M : Machine ℚ) {k : TriKind} {x : Call n r} {P : Rect n n}
    (hp : ReadsTriangle x k P) (B : Rect n r) :
    solveColumns M k x (x.ready B) r = some (x.ready (action M k (k.factor P) B)) := by
  have hend : finishedColumns B (action M k (k.factor P) B) r = action M k (k.factor P) B := by
    ext i j
    simp [finishedColumns,j.isLt]
  simpa only [hend] using columns_run M hp B r le_rfl

end Trsm

/-- Conventional BLAS substitution, dispatched on the four supported physical DTRSM calls. -/
def trsmPhysical (x : Call n r) (M : Machine ℚ) : Externals :=
  fun name args ins outs μ => do
    guard (name = "DTRSM" ∧ ins = x.triInputs ∧ outs = [(6,x.offB)])
    let k ← kind args
    guard (μ.store.get 1 0 = some (.int n) ∧ μ.store.get 2 0 = some (.int r) ∧
      μ.store.get 9 0 = some (.real 1) ∧ μ.store.get 4 0 = some (.int x.lda) ∧
      μ.store.get 7 0 = some (.int x.ldb))
    Trsm.solveColumns M k x μ r

/-- The selected backend depends on the ABI dimensions and physical views. The actual words
and current tape position are supplied afresh to each call. -/
theorem trsmPhysical_attach (s : RightHandSides n r) (f : Factorization n)
    (μ ν : Mem Value) (M : Machine ℚ) :
    trsmPhysical (s.attach f μ) M = trsmPhysical (s.attach f ν) M := rfl

/-- A single physical solve reads only the stored triangle for its flags. Its complete memory
result replaces just the active RHS rectangle with the computed scalar substitution words. -/
theorem trsm_physical_call_of_triangle (M : Machine ℚ) {k : TriKind} {x : Call n r}
    {P : Rect n n} (hp : Trsm.ReadsTriangle x k P) (B : Rect n r) :
    trsmPhysical x M "DTRSM" k.actuals x.triInputs [(6,x.offB)] (x.ready B) =
      some (x.ready (action M k (k.factor P) B)) := by
  have hk : kind k.actuals = some k := by cases k <;> rfl
  have ctl : (x.ready B).store.get 1 0 = some (.int n) ∧ (x.ready B).store.get 2 0 =
      some (.int r) ∧ (x.ready B).store.get 9 0 = some (.real 1) ∧
      (x.ready B).store.get 4 0 = some (.int x.lda) ∧ (x.ready B).store.get 7 0 =
      some (.int x.ldb) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  simpa [trsmPhysical,ctl,hk] using Trsm.run_of_triangle M hp B

/-- The same substitution implementation meets every generated DTRSM call on a packed factor. -/
theorem trsm_physical_calls {x : Call n r} {P : Rect n n}
    (h : ∀ (i j : Fin n), (x.aStore[x.offA + (j.val * x.lda + i.val)]?).join =
      some (.real (P i j))) (M : Machine ℚ) :
    TriCalls x (trsmPhysical x M) (fun k => action M k (k.factor P)) := by
  intro k b
  apply trsm_physical_call_of_triangle M _ b
  exact fun i j _ => h i j

end NLAlib.Fortran.Lu.Solve
