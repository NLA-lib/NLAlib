/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.BinarySolveExecution
public import NLAlib.Ops.Profiles.NearestMachine

/-!
# A total nearest-word reference for the binary kernel program

The supplied dense kernels and sampled words have the same semantics on both sides.
Scalar primitives of the checked program coincide with nearest-word arithmetic wherever the
exact result is in the magnitude range of the format.

## Main results

* `NLAlib.SpectralBisection.BinaryPrograms.kernelReference_call` proves agreement on each
  primitive under its explicit operand-range guard.
-/

@[expose] public section

namespace NLAlib.SpectralBisection.BinaryPrograms

open Ops ScalarArithmetic

variable {K : Type}

/-- Scalar range and domain conditions on the values of the operand blocks. -/
def scalarOperandRange (F : WordFormat K) : ScalarOp → List (List K) → Prop
  | .lit q, _ => F.inRange q
  | .add, [[x], [y]] => F.inRange (F.decode x + F.decode y)
  | .sub, [[x], [y]] => F.inRange (F.decode x - F.decode y)
  | .mul, [[x], [y]] => F.inRange (F.decode x * F.decode y)
  | .div, [[x], [y]] => F.decode y ≠ 0 ∧ F.inRange (F.decode x / F.decode y)
  | .sqrt, [[x]] => 0 ≤ F.decode x ∧ F.inRange (Real.sqrt (F.decode x))
  | _, _ => True

/-- Exact integer literals additionally require that the format contains the dimension.
The supplied matrix kernels, comparisons and tape draws need no scalar range premise. -/
def kernelGuard (F : WordFormat K) : PrimitiveRange.Guard AutomaticOp K
  | .inl (.scalar o), d, xs, _, m => ∀ ws,
    m.readBlocks xs ((F.machine.fn o).inLens d) = some ws → scalarOperandRange F o ws
  | .inl (.index .lit), d, _, _, _ => ∃ w, F.decode w = (d.headD 0 : ℕ)
  | .inl (.index .toScalar), d, _, _, _ => F.inRange (d.headD 0 : ℕ)
  | _, _, _, _, _ => True

/-- Scalar and matrix semantics for the mathematical reference. The parameter instructions
use their checked implementation, and do not occur in the inner solver. -/
noncomputable def kernelReference [Inhabited K] (F : WordFormat K) (mm : MatMulMap (K × K))
    (qr : QRMap (K × K)) : Interp AutomaticOp ScalarIndex.Queries K :=
  let A := (kernelInterp F mm qr).link kernelTable
  let D := denseInterp F.machine F.decode (EntryCodec.pair K) mm qr
  { A with call := Sum.elim D.call (fun o => A.call (.inr o)) }

/-- The reference executes its supplied product on the two copies of a square operand. -/
noncomputable instance [Inhabited K] (F : WordFormat K) (mm : MatMulMap (K × K))
    (qr : QRMap (K × K)) : Sign.HasCachedSquare mm (kernelReference F mm qr) :=
  Sign.HasCachedSquare.ofMul
    (denseInterp_isMatrixSquare F.machine F.decode (EntryCodec.pair K) mm qr _ _)

private theorem round_in {F : WordFormat K} {x : ℝ} (h : F.inRange x) :
    F.round x = some (F.nearest x) := by
  exact if_pos h

private theorem integer_in {F : WordFormat K} {n : ℕ} (h : ∃ w, F.decode w = n) :
    F.integer n = some (F.nearest n) := by
  obtain ⟨w, hw⟩ := h
  have h' := F.nearest_le n w
  rw [hw, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at h'
  have hr : F.inRange n := ⟨w, by rw [hw]⟩
  simp [WordFormat.integer, round_in hr, h']

private theorem apply_at {G H : BlockFn K} {d : List ℕ} {xs ys : List (ℕ × ℕ)}
    {τ : Tape K} {m m' : Mem K} (nd : H.nd = G.nd) (ins : H.inLens d = G.inLens d)
    (outs : H.outLens d = G.outLens d) (win : H.win d = G.win d) (stream : H.stream = G.stream)
    (val : ∀ ws zs, m.readBlocks xs (G.inLens d) = some ws →
      G.fn d (τ.window G.stream m.pos (G.win d)) ws = some zs →
      H.fn d (τ.window G.stream m.pos (G.win d)) ws = some zs)
    (run : G.apply d xs ys τ m = some m') : H.apply d xs ys τ m = some m' := by
  obtain ⟨hd, live, ws, zs, rd, hv, lens, room, rfl⟩ := BlockFn.apply_eq_some_iff.mp run
  apply BlockFn.apply_eq_some_iff.mpr
  rw [nd, ins, outs, win, stream]
  exact ⟨hd, live, ws, zs, rd, val _ _ rd hv, lens, room, rfl⟩

private theorem apply_bin {g h : K → K → Option K} {d xs ys} {τ : Tape K} {m m' : Mem K}
    (val : ∀ x y, m.readBlocks xs [1, 1] = some [[x], [y]] → h x y = g x y)
    (run : (BlockFn.bin g).apply d xs ys τ m = some m') :
    (BlockFn.bin h).apply d xs ys τ m = some m' := by
  apply apply_at (G := .bin g) (H := .bin h) rfl rfl rfl rfl rfl _ run
  intro ws zs rd hv
  simp only [BlockFn.bin_fn] at hv
  split at hv <;> try contradiction
  rename_i x y
  change (h x y).map _ = some zs
  rwa [val _ _ rd]

private theorem apply_un {g h : K → Option K} {d xs ys} {τ : Tape K} {m m' : Mem K}
    (val : ∀ x, m.readBlocks xs [1] = some [[x]] → h x = g x)
    (run : (BlockFn.un g).apply d xs ys τ m = some m') :
    (BlockFn.un h).apply d xs ys τ m = some m' := by
  apply apply_at (G := .un g) (H := .un h) rfl rfl rfl rfl rfl _ run
  intro ws zs rd hv
  simp only [BlockFn.un_fn] at hv
  split at hv <;> try contradiction
  rename_i x
  change (h x).map _ = some zs
  rwa [val _ rd]

/-- For the supplied-kernel driver the only restrictions on a reference primitive
are the given finite magnitude, divisor, square-root and dimension-literal tests. -/
theorem kernelReference_call [Inhabited K] (F : WordFormat K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K)) (τ : Tape K)
    (o : AutomaticOp) (d : List ℕ) (xs ys : List (ℕ × ℕ)) (m m' : Mem K)
    (h : kernelGuard F o d xs ys m) (r : (kernelReference F mm qr).call o d xs ys τ m = some m') :
    ((kernelInterp F mm qr).link kernelTable).call o d xs ys τ m = some m' := by
  cases o with
  | inr o => exact r
  | inl o =>
    cases o with
    | sample s => cases s; exact r
    | matrix o => cases o <;> exact r
    | index o =>
      cases o with
      | copy => exact r
      | lit | toScalar =>
        first
        | apply apply_at (G := F.machine.indexFn)
            (H := SampledBinary.functions F (.inr (.inr .lit)))
            rfl rfl rfl rfl rfl _ r
        | apply apply_at (G := F.machine.indexFn)
            (H := SampledBinary.functions F (.inr (.inr .toScalar)))
            rfl rfl rfl rfl rfl _ r
        intro ws zs rd hv
        change (some [[F.nearest (d.headD 0 : ℕ)]]) = some zs at hv
        first
        | change (F.integer ↑(d.headD 0)).map _ = some zs
          rw [integer_in h]; exact hv
        | change (F.round ↑(d.headD 0)).map _ = some zs
          rw [round_in h]; exact hv
    | scalar o =>
      cases o with
      | neg | copy => exact r
      | lit q =>
        obtain ⟨_, _, ws, zs, rd, _⟩ := BlockFn.apply_eq_some_iff.mp r
        have hr := round_in (h _ rd)
        change ((WordFn.literal (F.round q)).toBlockFn).apply d xs ys τ m = some m'
        rw [hr]; exact r
      | add | sub | mul =>
        apply apply_bin _ r
        intro x y rd
        exact round_in (h _ rd)
      | div =>
        apply apply_bin _ r
        intro x y rd
        obtain ⟨hne, hr⟩ := h _ rd
        rw [if_neg hne]
        exact round_in hr
      | sqrt =>
        apply apply_un _ r
        intro x rd
        obtain ⟨hx, hr⟩ := h _ rd
        rw [if_neg (not_lt.mpr hx)]
        exact round_in hr

/-- The actual supplied-kernel call stores the reference pair whenever all visited
scalar results are in range and the dimension literals fit. -/
theorem kernelSolve_writes [Inhabited K] (F : WordFormat K)
    (mm : MatMulMap (K × K)) (qr : QRMap (K × K))
    {R ε β : K} {n L fuel : ℕ} (B : Matrix (Fin n) (Fin n) (K × K)) {μ : Mem K} (τ : Tape K)
    {a par u dv : ℕ × ℕ} (lit : IsExactNatLit F.decode F.machine (max n 4))
    (live : μ.Live [a, par, u, dv])
    (cells : μ.store.readBlock a.1 a.2 (2 * (n * n)) = some ((EntryCodec.pair K).packFinMatrix B))
    (params : μ.store.readBlock par.1 par.2 3 = some [R, ε, β])
    (room : μ.Room [u, dv] [2 * (n * n), n])
    (disj : Fp.Disj (Store.inBlock u.1 u.2 (2 * (n * n))) (Store.inBlock dv.1 dv.2 n))
    (range : PrimitiveRange.Holds (kernelReference F mm qr) τ (kernelGuard F)
      (bisectionProgram (Op := AutomaticOp)).body (Env.frame [n, L, fuel] [a, par, u, dv]) μ) :
    let T := tapeMachine F.machine F.decode mm qr n μ.pos τ
    let result := eigh T fuel L B R ε β (eighSlotTree T n fuel R β 0 0 ⟨n, B, R, ε, L⟩)
    Writes .total (kernelInterp F mm qr) τ
      ((bisectionProgram (Op := AutomaticOp)).body.link kernelTable)
      (Env.frame [n, L, fuel] [a, par, u, dv]) (Fp.blocks [u, dv] [2 * (n * n), n])
      (fun ν => ν.pos = μ.pos + (L + 1) * levelSampleSize n ∧
        StoresResult n 0 0 u dv result ν.store) μ := by
  obtain ⟨hS, litRef, hMM, hQR, sample, cmp, idx⟩ :=
    denseInterp_contracts F.machine F.decode (EntryCodec.pair K) mm qr
  apply checkedSolve_writes kernelTable (kernelReference F mm qr) F.machine
    F.decode mm qr (fun o => hS o) ⟨litRef, litRef⟩ cmp hMM hQR ⟨idx, idx⟩ sample B τ
    (kernelGuard F) (kernelReference_call F mm qr τ) rfl rfl lit live cells params room disj range

end NLAlib.SpectralBisection.BinaryPrograms
