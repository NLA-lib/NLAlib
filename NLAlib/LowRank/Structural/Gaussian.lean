/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.OracleResources
public import NLAlib.Ops.Blas.Sampling
public import NLAlib.Ops.LinkCount
public import NLAlib.Ops.LinkWorkspace

/-!
# Gaussian starts for factored oracle routines

The wrapper has just an output port. It samples into scratch before any query and runs
the original deterministic routine through a signature inclusion. A pair of sketches
uses consecutive windows on one stream. The execution statements hold on every tape.

## Main results

* `NLAlib.LowRank.Gaussian.one_writes` handles one start block.
* `NLAlib.LowRank.Gaussian.two_writes` handles two start blocks.
-/

@[expose] public section

namespace NLAlib.LowRank.Gaussian

open Ops Ops.RealKernels Oracle

local notation "Core" => DenseSpectralOracleOp

/-- Keep the same local and oracle instructions and add a sample instruction. -/
abbrev Operation := Core ⊕ SampleOp

instance : Has BatchedOperatorOp Operation := Has.sumLeft _ _ _ inferInstance

/-- Every instruction of the deterministic solver is retained. -/
def includeCore : Table Core Operation CmpTst := fun o => .inr (.inl o)

/-- Fill one scratch block from the shared cursor. -/
def drawBlock (size : IExp) (b : ℕ) : Stmt Operation CmpTst :=
  .frame [size] [⟨b, .const 0⟩] (sampleVector Stream.gauss)

/-- Supply the first operand from the Gaussian stream. The remaining port is the output. -/
def one (R : Routine Core CmpTst) (x : IExp) : Routine Operation CmpTst where
  nd := R.nd
  ports := R.ports.drop 1
  draws d := x.eval d
  body := .alloc x <| .seq (drawBlock x 1) <|
    .frame (Routine.closeDims R.nd) [⟨1, .const 0⟩, ⟨0, .const 0⟩] (R.body.link includeCore)

/-- Sample the two input blocks in port order, advancing a single tape cursor. -/
def two (R : Routine Core CmpTst) (x y : IExp) : Routine Operation CmpTst where
  nd := R.nd
  ports := R.ports.drop 2
  draws d := (x.add y).eval d
  body := .alloc x <| .alloc y <| .seq (drawBlock x 1) <| .seq (drawBlock y 2) <|
    .frame (Routine.closeDims R.nd) [⟨1, .const 0⟩, ⟨2, .const 0⟩, ⟨0, .const 0⟩]
      (R.body.link includeCore)

/-- Column-major decoding of an arbitrary window, including empty blocks. -/
def block (τ : Tape ℝ) (base n l : ℕ) : Matrix (Fin n) (Fin l) ℝ :=
  (EntryCodec.scalar ℝ).matrix n l (τ.window Stream.gauss base (n * l))

variable {I : Interp Operation CmpTst ℝ} {τ : Tape ℝ} {s : Mem ℝ}
  {m n l p k z r : ℕ} {cut : Option ℕ} {d : List ℕ} {x y : IExp} {R : Routine Core CmpTst}

/-- A late cut specifies any best rank approximation, including at a singular-value tie. -/
def Output (cut : Option ℕ) (v : Mem ℝ) (b k : ℕ) (B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  match cut with
  | none => Factored v b k B
  | some j => BestFactors v b k j B

private theorem keep {B : Matrix (Fin m) (Fin n) ℝ} {u v : Store ℝ} {q a : ℕ}
    (hz : z < a) (he : Store.Below a u v) (h : Output cut ⟨u, q⟩ z k B) :
    Output cut ⟨v, q⟩ z k B := by
  have step (Y : Matrix (Fin m) (Fin n) ℝ) (hY : Factored ⟨u, q⟩ z k Y) :
      Factored ⟨v, q⟩ z k Y := by
    rcases hY with ⟨U, V, hU, hV, eq⟩
    exact ⟨U, V, (he.readBlock hz _ _).trans hU, (he.readBlock hz _ _).trans hV, eq⟩
  cases cut with
  | none => exact step B h
  | some j =>
    obtain ⟨Y, hY, hf⟩ := h
    exact ⟨Y, hY, step Y hf⟩

private theorem block_stored {b base : ℕ}
    (h : s.store.readBlock b 0 (n * l) = some (τ.window Stream.gauss base (n * l))) :
    Stored s b 0 (block τ base n l) := by
  unfold SpectralKernels.Stored block
  rw [EntryCodec.packFinMatrix_matrix _ _ _ _ (by simp [mul_comm])]
  exact h

private theorem dims (hd : R.nd = d.length) :
    IExp.evalList (d ++ [0]) (Routine.closeDims R.nd) = some d := by
  simpa [hd] using Routine.evalList_closeDims (fun i : Fin d.length => d.get i) [0]

/-- Run the deterministic one-sketch proof on the actual sampled matrix. -/
theorem one_writes (hS : IsSample I) (hd : R.nd = d.length)
    (hx : x.eval (d ++ [0]) = some (n * l))
    (f : Matrix (Fin n) (Fin l) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (h : ∀ {v : Mem ℝ} {b : ℕ} {X : Matrix (Fin n) (Fin l) ℝ},
      Stored v b 0 X → b < v.store.length → z < v.store.length →
      m * k + k * n ≤ v.store.len z →
      Writes .total (I.link includeCore) τ R.body (Env.frame d [(b, 0), (z, 0)])
        (Store.inBlock z 0 (m * k + k * n))
        (fun t => t.pos = v.pos ∧ Output cut t z k (f X)) v)
    (hz : z < s.store.length) (hc : m * k + k * n ≤ s.store.len z) :
    Writes .total I τ (one R x).body (Env.frame d [(z, 0)])
      (Store.inBlock z 0 (m * k + k * n))
      (fun t => t.pos = s.pos + n * l ∧ Output cut t z k (f (block τ s.pos n l))) s := by
  let a := s.store.length
  allocs_preserving [n * l]
  · simp [Env.frame, hx]
  · intro _ _ _ he ht
    exact ⟨ht.1, keep hz he ht.2⟩
  intro t ht hl he
  change t.length = a + 1 at ht
  have h₀ : t.len a = n * l := hl 0 (by simp)
  change z < a at hz
  refine Writes.frame_seq_le
    (sampleVector_writes (m := ⟨t, s.pos⟩) hS Stream.gauss (n := n * l) (y := (a, 0))
      (by simp [h₀]))
    (by simp [Env.frame, hx]) rfl (by simp [Mem.Live, ht])
    (Fp.inBlock_le_sup_above le_rfl) ?_
  rintro v ev ⟨read, pos⟩
  refine writes_frame (dims hd) (a := [(a, 0), (z, 0)]) rfl
    (by simp [Mem.Live, ev.length_eq, ht]; omega) ?_
  refine (Writes.link I includeCore (h (block_stored read) (by simp [ev.length_eq, ht])
    (by simp [ev.length_eq, ht]; omega)
    (by simpa [ev.len_eq, (he z hz).1] using hc))).mono le_sup_left ?_
  rintro _ _ ⟨hp, hf⟩
  exact ⟨hp.trans pos, hf⟩

/-- Run the deterministic two-sketch proof on the actual sampled matrix. -/
theorem two_writes (hS : IsSample I) (hd : R.nd = d.length)
    (hx : x.eval (d ++ [0]) = some (n * l))
    (hy : y.eval (d ++ [0]) = some (r * p))
    (f : Matrix (Fin n) (Fin l) ℝ → Matrix (Fin r) (Fin p) ℝ →
      Matrix (Fin m) (Fin n) ℝ)
    (h : ∀ {v : Mem ℝ} {b c : ℕ} {X : Matrix (Fin n) (Fin l) ℝ}
      {Y : Matrix (Fin r) (Fin p) ℝ},
      Stored v b 0 X → Stored v c 0 Y → b < v.store.length →
      c < v.store.length → z < v.store.length →
      m * k + k * n ≤ v.store.len z →
      Writes .total (I.link includeCore) τ R.body (Env.frame d [(b, 0), (c, 0), (z, 0)])
        (Store.inBlock z 0 (m * k + k * n))
        (fun t => t.pos = v.pos ∧ Output cut t z k (f X Y)) v)
    (hz : z < s.store.length) (hc : m * k + k * n ≤ s.store.len z) :
    Writes .total I τ (two R x y).body (Env.frame d [(z, 0)])
      (Store.inBlock z 0 (m * k + k * n))
      (fun t => t.pos = s.pos + n * l + r * p ∧
        Output cut t z k (f (block τ s.pos n l) (block τ (s.pos + n * l) r p))) s := by
  let a := s.store.length
  allocs_preserving [n * l, r * p]
  · simp [Env.frame, hx, hy]
  · intro _ _ _ he ht
    exact ⟨ht.1, keep hz he ht.2⟩
  intro t ht hl he
  change t.length = a + 2 at ht
  have h₀ : t.len a = n * l := hl 0 (by simp)
  have h₁ : t.len (a + 1) = r * p := hl 1 (by simp)
  change z < a at hz
  refine Writes.frame_seq_le
    (sampleVector_writes (m := ⟨t, s.pos⟩) hS Stream.gauss (n := n * l) (y := (a, 0))
      (by simp [h₀]))
    (by simp [Env.frame, hx]) rfl (by simp [Mem.Live, ht])
    (Fp.inBlock_le_sup_above le_rfl) ?_
  rintro v ev ⟨read, pos⟩
  refine Writes.frame_seq_le
    (sampleVector_writes (m := v) hS Stream.gauss (n := r * p) (y := (a + 1, 0))
      (by simp [ev.len_eq, h₁]))
    (by simp [Env.frame, hy]) rfl (by simp [Mem.Live, ev.length_eq, ht])
    (Fp.inBlock_le_sup_above (by omega)) ?_
  rintro w ew ⟨read', pos'⟩
  rw [pos] at read' pos'
  have hX := (block_stored read).keep ew (by simp [Store.inBlock])
  refine writes_frame (dims hd) (a := [(a, 0), (a + 1, 0), (z, 0)]) rfl
    (by simp [Mem.Live, ew.length_eq, ev.length_eq, ht]; omega) ?_
  refine (Writes.link I includeCore (h hX (block_stored read')
    (by simp [ew.length_eq, ev.length_eq, ht])
    (by simp [ew.length_eq, ev.length_eq, ht])
    (by simp [ew.length_eq, ev.length_eq, ht]; omega)
    (by simpa [ew.len_eq, ev.len_eq, (he z hz).1] using hc))).mono le_sup_left ?_
  rintro _ _ ⟨hp, hf⟩
  exact ⟨hp.trans pos', hf⟩

end NLAlib.LowRank.Gaussian
