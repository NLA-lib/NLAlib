/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Matrix.Factorizations.TriangularSolve.Routine
public import NLAlib.Ops.Control.Procedures
public import NLAlib.Ops.Blas.Sum

/-!
# Recursive forward substitution

Bisect a range of rows and solve the left half before the right. Leaves execute ordinary
multiply, subtract and divide operations on column-major data. The arithmetic order is that
of the existing forward substitution routine. This is a row-wise implementation of the
lower, non-unit, no-transpose triangular solve with unit vector increment. The matrix
leading dimension is an explicit argument and may include padding.

## Main results

* `NLAlib.TriangularSolve.Recursive.forwardRun` derives the execution height from the row count.
* `NLAlib.TriangularSolve.Recursive.forwardRun_returns` proves the rounded substitution trace.
-/

@[expose] public section

namespace NLAlib.TriangularSolve.Recursive

open Ops Computation

/-- Solve row `i` after its predecessors have been computed. The explicit operand views
carry offsets in the matrix and vector buffers. -/
def row : Routine ScalarOp Unit := routine% [ld, i] (L : ld * (i + 1), x : i + 1) → (x) {
  let t ← alloc 1;
  for j < i {
    call ScalarOp.mul [] (L[j * ld + i], x[j]) → (t);
    call ScalarOp.sub [] (x[i], t) → (x[i])
  };
  call ScalarOp.div [] (x[i], L[i * ld + i]) → (x[i])
}

/-- Compare two index dimensions. Scalar operations are supplied by the chosen data machine. -/
def interp {K : Type} (M : Machine K) : Interp ScalarOp Unit K :=
  (Interp.ofFns M.fn : Interp ScalarOp Empty K).withDimensionLT

/-- One procedure with frame dimensions `[ld, firstRow, rowCount]` and operands `[L, x]`.
Both recursive calls keep the original matrix and vector origins. -/
def procedure : Procedure Unit ScalarOp Unit := Id.run do
  let ld := IExp.var 0
  let firstRow := IExp.var 1
  let count := IExp.var 2
  let matrix : Operand := ⟨0, .var 3⟩
  let vector : Operand := ⟨1, .var 4⟩
  let args := [matrix, vector]
  let half := IExp.div count (.const 2)
  let left := Control.invoke () [ld, firstRow, half] args
  let right := Control.invoke () [ld, .add firstRow half, .sub count half] args
  -- The routine DSL gives the updated vector both an input and an output binder.
  let leaf := Control.core (.frame [ld, firstRow] [matrix, vector, vector] row.body)
  return ⟨3, 2, .branch () [.const 0, count] []
    (.branch () [count, .const 2] [] leaf (.seq left right)) (.core .skip)⟩

/-- Entry in a frame with dimensions `[ld, n]` and operands `[L, x]`. -/
def forward : Control Unit ScalarOp Unit :=
  .invoke () [.var 0, .const 0, .var 1] [⟨0, .var 2⟩, ⟨1, .var 3⟩]

/-- Run forward substitution at a logarithmic height derived from the number of rows. -/
def forwardRun {K : Type} (M : Machine K) (τ : Tape K) (ld n : ℕ) (L x : ℕ × ℕ) (m : Mem K) :=
  Control.run (fun _ => some procedure) (interp M) τ (4 * (Nat.clog 2 n + 1) + 1)
    forward (Env.frame [ld, n] [L, x]) m

variable {K : Type}

/-- A named call passes the original matrix and vector views into a smaller range. -/
private theorem run_invoke (M : Machine K) (τ : Tape K) (h : ℕ) (m : Mem K) {ρ : Env}
    {ds : List IExp} {args : List Operand} {ld first count : ℕ} {L x : ℕ × ℕ}
    (nd : ds.length = 3) (na : args.length = 2)
    (hd : IExp.evalList ρ.idx ds = some [ld, first, count])
    (ha : Operand.evalList ρ args = some [L, x]) (live : m.Live [L, x]) :
    Control.run (fun _ => some procedure) (interp M) τ (h + 1) (.invoke () ds args) ρ m =
      Control.run (fun _ => some procedure) (interp M) τ h procedure.body
        (Env.frame [ld, first, count] [L, x]) m := by
  have resolve : Control.resolve (fun _ => some procedure) () ds args = some procedure.body := by
    simp [Control.resolve, nd, na, procedure]
  simp [Control.run, resolve, Control.inFrame, hd, ha, live]

/-- If each leaf establishes the invariant at the next row, a recursive range establishes
it after all its rows, with the right half starting in the memory returned by the left. -/
private theorem run_range (M : Machine K) (τ : Tape K) (ld n : ℕ) (L x : ℕ × ℕ)
    (P : ℕ → Mem K → Prop) (live : ∀ i μ, P i μ → μ.Live [L, x])
    (step : ∀ i < n, ∀ μ, P i μ → ∃ last,
      eval (interp M) τ row.body (Env.frame [ld, i] [L, x, x]) μ = some last ∧ P (i + 1) last)
    (k count first : ℕ) (depth : Nat.clog 2 count < k) (bound : first + count ≤ n)
    (μ : Mem K) (start : P first μ) :
    ∃ last, Control.run (fun _ => some procedure) (interp M) τ (4 * k) procedure.body
      (Env.frame [ld, first, count] [L, x]) μ = .returned last ∧ P (first + count) last := by
  induction k generalizing first count μ with
  | zero => omega
  | succ k ih =>
    let env := Env.frame [ld, first, count] [L, x]
    let run := Control.run (fun _ => some procedure) (interp M) τ
    have test₀ : (interp M).testAt () [.const 0, .var 2] [] env μ =
        some (decide (0 < count)) := rfl
    have test₁ : (interp M).testAt () [.var 2, .const 2] [] env μ =
        some (decide (count < 2)) := rfl
    let args : List Operand := [⟨0, .var 3⟩, ⟨1, .var 4⟩]
    let half := IExp.div (.var 2) (.const 2)
    have enter (ds : List IExp) (a c : ℕ) (nd : ds.length = 3)
        (hd : IExp.evalList env.idx ds = some [ld, a, c]) (m : Mem K) (hm : P a m) :
        run (4 * k + 1) (.invoke () ds args) env m =
          run (4 * k) procedure.body (Env.frame [ld, a, c] [L, x]) m :=
      run_invoke M τ _ _ nd rfl hd rfl (live _ _ hm)
    change ∃ last, run (4 * k + 4) procedure.body env μ = .returned last ∧ _
    obtain rfl | rfl | hc : count = 0 ∨ count = 1 ∨ 2 ≤ count := by omega
    · exact ⟨μ, by simp [run, procedure, Control.run, test₀, Control.fromOption, eval], start⟩
    · obtain ⟨last, doneRow, post⟩ := step first (by omega) μ start
      have hl : μ.Live [L, x, x] := by simpa using live first μ start
      refine ⟨last, ?_, post⟩
      simp only [run, procedure, Id.run, pure, Pure.pure, Control.run, test₀]
      change Control.fromOption (if μ.Live [L, x, x] then
        eval (interp M) τ row.body (Env.frame [ld, first] [L, x, x]) μ else none) = _
      rw [if_pos hl, doneRow]
      rfl
    · obtain ⟨dl, dr⟩ := clog_halves_lt hc depth
      obtain ⟨mid, left, hmid⟩ := ih (count / 2) first dl (by omega) μ start
      obtain ⟨last, right, hlast⟩ := ih (count - count / 2) (first + count / 2) dr
        (by omega) mid hmid
      have leftCall := enter [.var 0, .var 1, half] _ _ rfl rfl μ start
      have rightCall := enter [.var 0, .add (.var 1) half, .sub (.var 2) half] _ _ rfl rfl mid hmid
      refine ⟨last, ?_, (by convert hlast using 1; omega)⟩
      have pos : 0 < count := by omega
      have many : ¬ count < 2 := by omega
      simp only [procedure, Id.run, pure, Pure.pure, run, Control.run, test₀, test₁, pos, many,
        decide_true, decide_false, if_true, Bool.false_eq_true, if_false]
      change Control.andThen (run (4 * k + 1) (.invoke () _ args) env μ)
        (fun m => run (4 * k + 1) (.invoke () _ args) env m) = _
      rw [leftCall.trans left]
      change run (4 * k + 1) (.invoke () _ args) env mid = _
      exact rightCall.trans right

/-- A leaf updates exactly its own RHS entry and releases its product scratch. The matrix
hypothesis covers the lower triangular entries actually read, independently of padding. -/
private theorem row_writes (M : Machine K) (τ : Tape K) (ld i : ℕ) (L x : ℕ × ℕ) (μ : Mem K)
    (A W : ℕ → K) (live : μ.Live [L, x]) (apart : L.1 ≠ x.1)
    (matrix : ∀ j ≤ i, μ.store.get L.1 (L.2 + j * ld + i) = some (A j))
    (rhs : ∀ j ≤ i, μ.store.get x.1 (x.2 + j) = some (W j)) :
    Writes .total (interp M) τ row.body (Env.frame [ld, i] [L, x, x])
      (Store.inBlock x.1 (x.2 + i) 1) (fun last => last.pos = μ.pos ∧
        last.store.get x.1 (x.2 + i) = some (M.div (mulSubWord M A W (W i) i) (A i))) μ := by
  have hl : L.1 < μ.store.length := live L (by simp)
  have hx : x.1 < μ.store.length := live x (by simp)
  have scalar : IsScalar M (interp M) :=
    isScalar_ofFns (Tst := Empty) M M.fn (fun _ => rfl)
  apply writes_alloc (n := 1) rfl
  intro s _ size below
  refine (writes_mulSubDiv (τ := τ) (m := ⟨s, μ.pos⟩) scalar (N := i) rfl
    (p := fun j => (L.1, L.2 + j * ld + i)) (q := fun j => (x.1, x.2 + j))
    (z := (x.1, x.2 + i)) (w := (μ.store.length, 0)) (e := (L.1, L.2 + i * ld + i))
    (A := A) (B := W) (v := W i) (D := A i)
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ _ => rfl)
    (fun j hj => below.get_of hl (matrix j hj.le))
    (fun j hj => below.get_of hx (rhs j hj.le)) (below.get_of hx (rhs i le_rfl))
    (below.get_of hl (matrix i le_rfl)) (Nat.ne_of_lt hx)
    (fun _ _ eq => apart (by simpa using congrArg Prod.fst eq))
    (fun j hj eq => by have := congrArg Prod.snd eq; simp at this; omega)
    (fun _ _ => Nat.ne_of_lt hl) (fun _ _ => Nat.ne_of_lt hx)
    (fun eq => apart (by simpa using congrArg Prod.fst eq)) (Nat.ne_of_lt hl)
    (by change 0 < s.len μ.store.length; omega)).mono
    (sup_le_sup_left (Fp.inBlock_le_inBuf _ _ _) _) ?_
  rintro last _ ⟨hp, value⟩ final _ release
  exact ⟨hp, release.get_of hx value⟩

/-- For any valid leading dimension and live distinct matrix and RHS buffers, recursive
forward substitution returns the standard rounded substitution trace. Only the RHS window
can change. Padding and the unused upper triangle need no initialized values. -/
theorem forwardRun_returns [Inhabited K] {M : Machine K} {u : ℝ} {dec : K → ℝ}
    (model : StdModel u dec M) (τ : Tape K) {ld n : ℕ}
    {L x : ℕ × ℕ} {m : Mem K} (live : m.Live [L, x]) (apart : L.1 ≠ x.1)
    {T : ℕ → ℕ → K} (matrix : ∀ i < n, ∀ j ≤ i,
      m.store.get L.1 (L.2 + j * ld + i) = some (T i j))
    {xs : List K} (rhs : m.store.readBlock x.1 x.2 n = some xs)
    (diagonal : ∀ i < n, dec (T i i) ≠ 0) :
    ∃ last ys, forwardRun M τ ld n L x m = .returned last ∧
      m.store.EqOff (Store.inBlock x.1 x.2 n) last.store ∧ last.pos = m.pos ∧
      last.store.readBlock x.1 x.2 n = some ys ∧
      IsSubstTrace (fun _ => RelErr u) (fun i j => dec (T i j))
        (fun i => dec (vec xs i)) n (fun i => dec (vec ys i)) := by
  let P (i : ℕ) (μ : Mem K) := m.store.EqOff (Store.inBlock x.1 x.2 n) μ.store ∧
    μ.pos = m.pos ∧ ∃ W, CellsHold μ.store x.1 x.2 n W ∧
      (∀ j, i ≤ j → j < n → W j = vec xs j) ∧
      SubstPrefix u dec (fun r j => dec (T r j)) (fun j => dec (vec xs j)) id W i
  have init : P 0 m := ⟨.refl _ _, rfl, vec xs, .of_readBlock rhs,
    fun _ _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have keepLive : ∀ i μ, P i μ → μ.Live [L, x] := fun _ _ h => live.congr h.1.length_eq
  have step (i : ℕ) (hi : i < n) (μ : Mem K) (inv : P i μ) :
      ∃ last, eval (interp M) τ row.body (Env.frame [ld, i] [L, x, x]) μ = some last ∧
        P (i + 1) last := by
    obtain ⟨frame, pos, W, words, orig, trace⟩ := inv
    have coeff (j : ℕ) (hj : j ≤ i) := (frame.get_eq (b := L.1) (i := L.2 + j * ld + i)
      (fun h => apart h.1)).trans (matrix i hi j hj)
    obtain ⟨last, ok, fr, hp, value⟩ := row_writes M τ ld i L x μ (T i) W
      (live.congr frame.length_eq) apart coeff (fun j hj => words j (by omega))
    refine ⟨last, ok, frame.trans (fr.mono (Fp.inBlock_le_inBlock (by omega) (by omega))),
      hp.trans pos, _, words.update (w := L) (fr.mono (fun _ _ => Or.inl)) apart value, ?_, ?_⟩
    · intro j hj hjn
      rw [Function.update_of_ne (show j ≠ i by omega)]
      exact orig j (by omega) hjn
    · exact trace.succ model hi (fun _ _ _ _ e => e)
        (by simp only [id_eq, orig i le_rfl hi]) rfl (diagonal i hi)
  obtain ⟨last, run, frame, pos, W, words, _, trace⟩ := run_range M τ ld n L x P keepLive step
    (Nat.clog 2 n + 1) n 0 (Nat.lt_succ_self _) (by omega) m init
  have entry := run_invoke M τ (4 * (Nat.clog 2 n + 1)) m
    (ρ := Env.frame [ld, n] [L, x]) (ds := [.var 0, .const 0, .var 1])
    (args := [⟨0, .var 2⟩, ⟨1, .var 3⟩]) rfl rfl (ld := ld) (first := 0) (count := n) rfl rfl live
  refine ⟨last, _, entry.trans run, frame, pos, words.readBlock, fun i hi => ?_⟩
  obtain ⟨s, hs, quotient⟩ := trace i (by omega)
  refine ⟨s, isSubstRowTrace_congr_solution hs (fun j hj => ?_), ?_⟩
  · simp only [id_eq, vec_map_range W (show j < n by omega)]
  · simpa only [id_eq, vec_map_range W hi] using quotient

end NLAlib.TriangularSolve.Recursive
