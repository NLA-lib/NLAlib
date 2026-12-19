/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Krylov.Oracle.Solvers
public import NLAlib.Krylov.Oracle.LeastSquares
public import NLAlib.Ops.Blas.Fill

/-!
# Buffer invariants for fixed-workspace Krylov iterations

Slot zero names the input, slot one the output, and successive slots name
allocated buffers. A list records only values needed by subsequent operations.

## Main results

* `NLAlib.Krylov.OracleSolvers.Registers.Runs.seq` composes verified statements.
* `NLAlib.Krylov.OracleSolvers.Registers.Runs.forget` drops dead temporary values.
-/

@[expose] public section

namespace NLAlib.Krylov.OracleSolvers.Registers

open Ops Ops.RealKernels SpectralKernels
open scoped Matrix

/-- Addresses of buffers in a fixed allocation. -/
abbrev Addresses := ℕ → ℕ × ℕ

/-- The mathematical contents of a buffer. -/
inductive Value where
  /-- A scalar cell. -/
  | scalar (r : ℝ)
  /-- One vector. -/
  | vec {n : ℕ} (v : Fin n → ℝ)
  /-- A column-major block. -/
  | mat {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ)

/-- The actual entries stored by Ops. -/
noncomputable def Value.words : Value → List ℝ
  | .scalar r => [r]
  | .vec v => List.ofFn v
  | .mat a => (EntryCodec.scalar ℝ).packFinMatrix a

/-- Newest binding first, so overwriting a temporary is constant time. -/
abbrev File := List (ℕ × Value)

/-- The latest write to a slot. -/
def lookup : File → ℕ → Option Value
  | [], _ => none
  | (j, v) :: xs, i => if i = j then some v else lookup xs i

/-- A layout fixes the slot addresses, capacities and allowed writes. -/
structure Layout where
  /-- Locations of the buffers. -/
  ptr : Addresses
  /-- Writable region. -/
  region : Fp

/-- Footprint of one buffer. -/
def Layout.block (L : Layout) (i n : ℕ) := Store.inBlock (L.ptr i).1 (L.ptr i).2 n

/-- The invariant covers all live buffers and all retained values. -/
structure Ready (L : Layout) (d : List ℕ) (f : File) (s : Mem ℝ) : Prop where
  /-- Different slots belong to distinct buffers. -/
  apart : ∀ {i j}, i ≠ j → (L.ptr i).1 ≠ (L.ptr j).1
  /-- Every declared slot is allocated. -/
  live : ∀ {i n}, d[i]? = some n → (L.ptr i).1 < s.store.length
  /-- All writable entries fit. -/
  room : ∀ {i n}, d[i]? = some n → i ≠ 0 → (L.ptr i).2 + n ≤ s.store.len (L.ptr i).1
  /-- Only the input is read-only. -/
  cover : ∀ {i n}, d[i]? = some n → i ≠ 0 → L.block i n ≤ L.region
  /-- Each retained value agrees with the concrete memory. -/
  read : ∀ {i v}, lookup f i = some v → ∀ {n}, d[i]? = some n →
    s.store.readBlock (L.ptr i).1 (L.ptr i).2 n = some v.words

variable {L : Layout} {d : List ℕ} {f g j : File} {s t : Mem ℝ} {x y z n : ℕ}
  {I : Interp DenseSpectralOracleOp CmpTst ℝ} {ρ : Env} {τ : Tape ℝ}
  {c c' : Stmt DenseSpectralOracleOp CmpTst}

/-- Only the destination changes in a single-buffer update. -/
theorem Ready.put (h : Ready L d f s) (hz : d[z]? = some n)
    (fr : s.store.EqOff (L.block z n) t.store) (v : Value)
    (hv : t.store.readBlock (L.ptr z).1 (L.ptr z).2 n = some v.words) :
    Ready L d ((z, v) :: f) t := by
  refine ⟨h.apart, fun {i k} hi => by rw [fr.length_eq]; exact h.live hi,
    fun {i k} hi => ?_, h.cover, ?_⟩
  · rw [fr.len_eq]; exact h.room hi
  intro i w hi k hk
  by_cases he : i = z
  · subst i
    obtain rfl := Option.some.inj (hz.symm.trans hk)
    simp only [lookup, if_true, Option.some.injEq] at hi
    exact hi ▸ hv
  · simp only [lookup, if_neg he] at hi
    exact fr.keep (Store.readsOnly_readBlock _ _ _ _)
      (Fp.disj_inBlock_of_ne (h.apart (Ne.symm he))) (h.read hi hk)

/-- A total fragment, preserving the tape position and the layout. -/
def Runs (I : Interp DenseSpectralOracleOp CmpTst ℝ) (L : Layout) (d : List ℕ)
    (ρ : Env) (c : Stmt DenseSpectralOracleOp CmpTst) (f g : File) : Prop :=
  ∀ ⦃τ : Tape ℝ⦄ ⦃s : Mem ℝ⦄, Ready L d f s →
    Writes .total I τ c ρ L.region (fun t => t.pos = s.pos ∧ Ready L d g t) s

/-- Sequence two fragments with matching intermediate values. -/
theorem Runs.seq (a : Runs I L d ρ c f g) (b : Runs I L d ρ c' g j) :
    Runs I L d ρ (.seq c c') f j := by
  intro τ s h
  refine Writes.seq_le (a h) le_rfl ?_
  intro t _ ht
  exact (b ht.2).mono le_rfl fun _ _ hu => ⟨hu.1.trans ht.1, hu.2⟩

/-- Drop all but a finite list of live bindings. -/
theorem Ready.retain (h : Ready L d f s) (hg : ∀ p ∈ g, lookup f p.1 = some p.2) :
    Ready L d g s := by
  refine ⟨h.apart, h.live, h.room, h.cover, ?_⟩
  intro i v hi n hn
  refine h.read (hg (i, v) ?_) hn
  clear hg
  induction g with
  | nil => simp [lookup] at hi
  | cons p g ih =>
    obtain ⟨k, w⟩ := p
    simp only [lookup] at hi
    split at hi
    · obtain rfl := Option.some.inj hi
      subst k
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hi)

/-- A loop can forget all scratch values before the next iteration. -/
theorem Runs.forget (a : Runs I L d ρ c f g) (hj : ∀ p ∈ j, lookup g p.1 = some p.2) :
    Runs I L d ρ c f j := by
  intro τ s h
  exact (a h).mono le_rfl fun _ _ ht => ⟨ht.1, ht.2.retain hj⟩

/-- Wrap a verified fragment in the calling environment. -/
theorem Runs.frame {ds : List IExp} {args : List Operand} {ns : List ℕ} {ps : List (ℕ × ℕ)}
    (a : Runs I L d (Env.frame ns ps) c f g) (hd : IExp.evalList ρ.idx ds = some ns)
    (ha : Operand.evalList ρ args = some ps) (hl : ∀ {s}, Ready L d f s → s.Live ps) :
    Runs I L d ρ (.frame ds args c) f g := by
  intro τ s h
  exact (a h).in_frame hd ha (hl h)

/-- A scalar read from the file gives an actual stored word. -/
theorem Ready.get (h : Ready L d f s) {r : ℝ} (hx : lookup f x = some (.scalar r))
    (dx : d[x]? = some 1) : s.store.get (L.ptr x).1 (L.ptr x).2 = some r := by
  simpa [Value.words] using Store.get_of_readBlock (h.read hx dx) Nat.zero_lt_one (0 : ℝ)

/-- Lift a scalar contract to a write in the register file. -/
theorem single {r : ℝ} (dz : d[z]? = some 1) (nz : z ≠ 0)
    (hs : ∀ {s τ}, Ready L d f s → Writes .total I τ c ρ (L.block z 1)
      (fun t => t.pos = s.pos ∧ t.store.get (L.ptr z).1 (L.ptr z).2 = some r) s) :
    Runs I L d ρ c f ((z, .scalar r) :: f) := by
  intro τ s h
  exact (hs h).mono (h.cover dz nz) fun _ fr ht =>
    ⟨ht.1, h.put dz fr _ (Store.readBlock_one_of_get ht.2)⟩

variable {ins outs : List Operand} {out : Operand} {a b : ℝ}

/-- Load a literal. -/
theorem lit (h : ExactLocal I) (z : ℕ) (r : ℚ) (dz : d[z]? = some 1) (nz : z ≠ 0)
    (ho : out.eval ρ = some (L.ptr z)) :
    Runs I L d ρ (.call (Has.inj (ScalarOp.lit r)) [] [] [out]) f ((z, .scalar r) :: f) := by
  refine single dz nz ?_
  intro s τ H
  exact writes_call_const (h.scalar (.lit r)) ho trivial (H.room dz nz)

/-- Scalar negation, including in-place updates. -/
theorem neg (h : ExactLocal I) (x z : ℕ) (hx : lookup f x = some (.scalar a))
    (dx : d[x]? = some 1) (dz : d[z]? = some 1) (nz : z ≠ 0)
    (hi : Operand.evalList ρ ins = some [L.ptr x])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj ScalarOp.neg) [] ins outs) f ((z, .scalar (-a)) :: f) := by
  refine single dz nz ?_
  intro s τ H
  exact writes_call_un (h.scalar .neg) hi ho trivial (H.get hx dx) rfl (H.room dz nz)

/-- Scalar multiplication. -/
theorem mul (h : ExactLocal I) (x y z : ℕ) (hx : lookup f x = some (.scalar a))
    (hy : lookup f y = some (.scalar b)) (dx : d[x]? = some 1) (dy : d[y]? = some 1)
    (dz : d[z]? = some 1) (nz : z ≠ 0)
    (hi : Operand.evalList ρ ins = some [L.ptr x, L.ptr y])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj ScalarOp.mul) [] ins outs) f ((z, .scalar (a * b)) :: f) := by
  refine single dz nz ?_
  intro s τ H
  exact writes_call_bin (h.scalar .mul) hi ho trivial (H.get hx dx) (H.get hy dy) rfl
    (fun _ => ⟨by simp [H.live dx, H.live dy, H.live dz], H.room dz nz⟩)

/-- Scalar copy, including in-place updates. -/
theorem move (h : ExactLocal I) (x z : ℕ) (hx : lookup f x = some (.scalar a))
    (dx : d[x]? = some 1) (dz : d[z]? = some 1) (nz : z ≠ 0)
    (hi : Operand.evalList ρ ins = some [L.ptr x])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj ScalarOp.copy) [] ins outs) f ((z, .scalar a) :: f) := by
  refine single dz nz ?_
  intro s τ H
  exact writes_call_un (h.scalar .copy) hi ho trivial (H.get hx dx) rfl (H.room dz nz)

/-- Scalar square root, including in-place updates. -/
theorem root (h : ExactLocal I) (x z : ℕ) (hx : lookup f x = some (.scalar a))
    (dx : d[x]? = some 1) (dz : d[z]? = some 1) (nz : z ≠ 0)
    (hi : Operand.evalList ρ ins = some [L.ptr x])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj ScalarOp.sqrt) [] ins outs) f
      ((z, .scalar (Real.sqrt a)) :: f) := by
  refine single dz nz ?_
  intro s τ H
  exact writes_call_un (h.scalar .sqrt) hi ho trivial (H.get hx dx) rfl (H.room dz nz)

/-- Scalar addition. -/
theorem plus (h : ExactLocal I) (x y z : ℕ) (hx : lookup f x = some (.scalar a))
    (hy : lookup f y = some (.scalar b)) (dx : d[x]? = some 1) (dy : d[y]? = some 1)
    (dz : d[z]? = some 1) (nz : z ≠ 0)
    (hi : Operand.evalList ρ ins = some [L.ptr x, L.ptr y])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj ScalarOp.add) [] ins outs) f ((z, .scalar (a + b)) :: f) := by
  refine single dz nz ?_
  intro s τ H
  exact writes_call_bin (h.scalar .add) hi ho trivial (H.get hx dx) (H.get hy dy) rfl
    (fun _ => ⟨by simp [H.live dx, H.live dy, H.live dz], H.room dz nz⟩)

/-- Scalar division. -/
theorem divide (h : ExactLocal I) (x y z : ℕ) (hx : lookup f x = some (.scalar a))
    (hy : lookup f y = some (.scalar b)) (dx : d[x]? = some 1) (dy : d[y]? = some 1)
    (dz : d[z]? = some 1) (nz : z ≠ 0)
    (hi : Operand.evalList ρ ins = some [L.ptr x, L.ptr y])
    (ho : Operand.evalList ρ outs = some [L.ptr z]) :
    Runs I L d ρ (.call (Has.inj ScalarOp.div) [] ins outs) f ((z, .scalar (a / b)) :: f) := by
  refine single dz nz ?_
  intro s τ H
  exact writes_call_bin (h.scalar .div) hi ho trivial (H.get hx dx) (H.get hy dy) rfl
    (fun _ => ⟨by simp [H.live dx, H.live dy, H.live dz], H.room dz nz⟩)

/-- Load a real zero. -/
theorem zero (h : ExactLocal I) (z : ℕ) (dz : d[z]? = some 1) (nz : z ≠ 0)
    (ho : out.eval ρ = some (L.ptr z)) :
    Runs I L d ρ (.call (Has.inj (ScalarOp.lit 0)) [] [] [out]) f ((z, .scalar 0) :: f) := by
  intro τ s H
  simpa only [Rat.cast_zero] using lit (f := f) h z 0 dz nz ho (τ := τ) H

/-- Load a real one. -/
theorem one (h : ExactLocal I) (z : ℕ) (dz : d[z]? = some 1) (nz : z ≠ 0)
    (ho : out.eval ρ = some (L.ptr z)) :
    Runs I L d ρ (.call (Has.inj (ScalarOp.lit 1)) [] [] [out]) f ((z, .scalar 1) :: f) := by
  intro τ s H
  simpa only [Rat.cast_one] using lit (f := f) h z 1 dz nz ho (τ := τ) H

/-- The sign test inspects the current word in memory. -/
theorem branch (h : ExactLocal I) (x : ℕ) (hx : lookup f x = some (.scalar a))
    (dx : d[x]? = some 1) (hi : Operand.evalList ρ ins = some [L.ptr x])
    (hp : 0 < a → Runs I L d ρ c f g) (hn : ¬0 < a → Runs I L d ρ c' f g) :
    Runs I L d ρ (.ite (Has.inj CmpTst.isPos) [] ins c c') f g := by
  intro τ s H
  have he := h.cmp.test_isPos (d := []) (x := L.ptr x) (m := s) (H.get hx dx)
  by_cases ha : 0 < a
  · exact writes_ite rfl hi (by simpa [ha] using he) (hp ha H)
  · exact writes_ite rfl hi (by simpa [ha] using he) (hn ha H)

/-- Execute the guard on a denominator known to be nonnegative. -/
theorem quotient_run (h : ExactLocal I) (x y z : ℕ) (hx : lookup f x = some (.scalar a))
    (hy : lookup f y = some (.scalar b)) (dx : d[x]? = some 1) (dy : d[y]? = some 1)
    (dz : d[z]? = some 1) (nz : z ≠ 0) (hb : 0 ≤ b) :
    Runs I L d (Env.frame [] [L.ptr x, L.ptr y, L.ptr z]) quotient f
      ((z, .scalar (a / b)) :: f) := by
  unfold quotient
  refine branch h y hy dy rfl (fun _ => divide h x y z hx hy dx dy dz nz rfl rfl) ?_
  intro hn
  rw [le_antisymm (le_of_not_gt hn) hb, div_zero]
  exact zero h z dz nz rfl

end NLAlib.Krylov.OracleSolvers.Registers
