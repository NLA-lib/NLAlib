/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.SpectralBisection.AutomaticTransforms
public import NLAlib.Eigensolvers.Schur.Residual

/-!
# Output branches of the counted automatic bisection program

## Main results

* `NLAlib.SpectralBisection.automaticZero_writes` gives the exact zero-branch result.
-/

@[expose] public section

namespace NLAlib.SpectralBisection
open Ops

/-- A zero scale produces the identity basis and zero eigenvalues without drawing from the tape.
[Shah2024, Section 4] -/
theorem automaticZero_writes {Op Tst : Type} [Has ScalarOp Op]
    {I : Interp Op Tst ℝ} {M : Machine ℝ} (hS : IsScalar M I)
    (h0 : M.lit 0 = 0) (h1 : M.lit 1 = 1) {τ : Tape ℝ} {m : Mem ℝ}
    {n : ℕ} {q e : ℕ × ℕ} {ρ : Env} {ds : List IExp} {qa ea : List Operand}
    (hd : IExp.evalList ρ.idx ds = some [n]) (hqa : Operand.evalList ρ qa = some [q])
    (hea : Operand.evalList ρ ea = some [e]) (hlq : m.Live [q]) (hle : m.Live [e])
    (hq : q.2 + 2 * (n * n) ≤ m.store.len q.1) (he : e.2 + n ≤ m.store.len e.1)
    (hne : e.1 ≠ q.1) :
    Writes .total I τ
      ((Stmt.frame ds qa PairMatrix.identity).seq
        (.frame ds ea (fillMap (Has.inj (ScalarOp.lit 0))))) ρ
      (Store.inBlock q.1 q.2 (2 * (n * n)) ⊔ Store.inBlock e.1 e.2 n)
      (fun ν => HoldsMatrix q (1 : Matrix (Fin n) (Fin n) ℂ) ν.store ∧
        ν.store.readBlock e.1 e.2 n = some (List.replicate n 0) ∧ ν.pos = m.pos) m := by
  refine (writes_frame hd hqa hlq (PairMatrix.identity_writes hS hq)).seq
    fun μ hfr ⟨hu, hp⟩ => ?_
  have hId : HoldsMatrix q (1 : Matrix (Fin n) (Fin n) ℂ) μ.store :=
    Schur.holdsMatrix_one_of_holdsVec (by simpa only [h0, h1] using hu)
  have hfill := fillMap_writes_readBlock (m := μ) (τ := τ) (y := e)
    (hS (.lit 0)) (by rwa [hfr.len_eq] : e.2 + n ≤ μ.store.len e.1)
  refine (writes_frame hd hea (hle.congr hfr.length_eq) hfill).mono le_rfl ?_
  intro ν hfr' ⟨hv, hp'⟩
  exact ⟨hId.of_eqOff hfr' (Fp.disj_inBlock_of_ne hne), h0 ▸ hv, hp'.trans hp⟩

/-- The last operation in the nonzero branch scales the eigenvalues, preserving the packed
basis and the tape position. [Shah2024, Section 4] -/
theorem automaticRescale_writes {Op Tst : Type} [Has ParameterOp Op]
    {I : Interp Op Tst ℝ}
    (hI : I.IsFn .total (Has.inj (ParameterOp.binary .mul))
      (.bin fun u v => some (u * v)) AnyOperands)
    {τ : Tape ℝ} {m : Mem ℝ} {n : ℕ} {scale : ℕ × ℕ} {s : ℝ}
    {q : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℝ}
    (hs : m.store.get scale.1 scale.2 = some s) (hne : 4 ≠ scale.1)
    (hq : HoldsMatrix (3, 0) q m.store)
    (he : m.store.readBlock 4 0 n = some (List.ofFn d)) (hr : n ≤ m.store.len 4) :
    Writes .total I τ (parameterMapWithWord .mul true) (Env.frame [n] [(4, 0), scale])
      (Store.inBlock 4 0 n)
      (fun ν => automaticResult n ν = some (q, fun i => s * d i) ∧ ν.pos = m.pos) m := by
  let v (i : ℕ) := if hi : i < n then d ⟨i, hi⟩ else 0
  have hv : m.store.HoldsVec 4 0 n v := by
    intro i hi
    simpa [v, hi] using Store.get_of_readBlock he (j := i) hi 0
  refine (parameterMapWithWord_writes (x := (4, 0)) hI true hne hv hs (by simpa)).mono le_rfl ?_
  intro ν hfr ⟨hw, hp⟩
  have hq' := hq.of_eqOff hfr (Fp.disj_inBlock_of_ne (by decide))
  have he' := Store.holdsVec_iff_readBlock.mp hw
  refine ⟨?_, hp⟩
  unfold automaticResult
  change ν.store.readBlock 3 0 (2 * (n * n)) = some (matrixWords q) at hq'
  rw [hq', he']
  simp [v]

/-- The two runtime binders pass the selected depth and iteration limit to their continuation
when the values fit the profile's declared capacities. -/
theorem automaticLimits_writes {Op Tst : Type} [Has IdxTst Tst]
    {I : Interp Op Tst ℝ} (hI : IsToNat id I) {τ : Tape ℝ} {m : Mem ℝ} {ρ : Env}
    {n a b L c : ℕ} {lArg cArg : Operand} {lBound cBound : IExp}
    {body : Stmt Op Tst} {F : Fp} {P : Mem ℝ → Prop}
    (hl : lArg.eval ρ = some (6, 0)) (hc : cArg.eval (ρ.pushIdx L) = some (6, 1))
    (hbl : lBound.eval ρ.idx = some (n + a + 20))
    (hbc : cBound.eval (ρ.pushIdx L).idx = some (8 * a + 16 * n + 4 * b + 200))
    (hL : m.store.get 6 0 = some (L : ℝ)) (hC : m.store.get 6 1 = some (c : ℝ))
    (hlCap : L ≤ n + a + 20) (hcCap : c ≤ 8 * a + 16 * n + 4 * b + 200)
    (hw : Writes .total I τ body ((ρ.pushIdx L).pushIdx c) F P m) :
    Writes .total I τ (.bindIdx (Has.inj IdxTst.toNat) [lArg] lBound
      (.bindIdx (Has.inj IdxTst.toNat) [cArg] cBound body)) ρ F P m := by
  apply writes_bindIdx_of_decode_nat hI hl hbl hL rfl hlCap
  exact writes_bindIdx_of_decode_nat hI hc hbc hC rfl hcCap hw

/-- The counted solve at the selected depth and sign iteration limit writes the word-algorithm
result. Its final scaling returns eigenvalues in the original input units. -/
theorem automaticSolveRescale_writes {Op Tst : Type} [Has ScalarOp Op] [Has IndexOp Op]
    [Has SampleOp Op] [Has MatrixOp Op] [Has ParameterOp Op] [Has CmpTst Tst] [Has IdxTst Tst]
    (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    {I : Interp Op Tst ℝ} (hS : IsScalar M I) (hL : DimensionLiterals M I)
    (hC : IsCmp id I) [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm I)
    (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr I) (hQ : IndexQueries id I) (hSample : IsSample I)
    (hMul : I.IsFn .total (Has.inj (ParameterOp.binary .mul))
      (.bin fun u v => some (u * v)) AnyOperands)
    {n L c : ℕ} {τ : Tape ℝ} {m : Mem ℝ} {s eps beta : ℝ}
    (A : Matrix (Fin n) (Fin n) (ℝ × ℝ))
    {ρ : Env} {ds rs : List IExp} {args rargs : List Operand}
    (hds : IExp.evalList ρ.idx ds = some [n, L, c])
    (hargs : Operand.evalList ρ args = some [(7, 0), (5, 0), (3, 0), (4, 0)])
    (hrs : IExp.evalList ρ.idx rs = some [n])
    (hrargs : Operand.evalList ρ rargs = some [(4, 0), (9, 0)])
    (hLit : IsExactNatLit id M (max n 4)) (hlive : 9 < m.store.length)
    (hA : m.store.readBlock 7 0 (2 * (n * n)) = some ((EntryCodec.pair ℝ).packFinMatrix A))
    (hPar : m.store.readBlock 5 0 3 = some [1, eps, beta]) (hs : m.store.get 9 0 = some s)
    (hq : 2 * (n * n) ≤ m.store.len 3) (he : n ≤ m.store.len 4) :
    let H := tapeMachine M id mm qr n m.pos τ
    let result := eigh H c L A 1 eps beta
      (eighSlotTree H n c 1 beta 0 0 (EighNode.mk n A 1 eps L))
    Writes .total I τ ((Stmt.frame ds args (solve node)).seq
      (.frame rs rargs (parameterMapWithWord .mul true))) ρ
      (Fp.blocks [(3, 0), (4, 0)] [2 * (n * n), n])
      (fun ν => automaticResult n ν = some (decodeMatrix id result.1, fun i => s * result.2 i) ∧
        ν.pos = m.pos + (L + 1) * levelSampleSize n) m := by
  dsimp only
  have hw := allocatedSolve_writes (Op := Op) (Tst := Tst) M id mm qr 1 eps beta A
    (τ := τ) (L := L) (fuel := c) (a := (7, 0)) (par := (5, 0)) (u := (3, 0)) (dv := (4, 0))
    hS hL hC hMM hQR hQ hSample hLit (by simp [Mem.Live]; omega) hA hPar
    (by simpa [Mem.Room] using And.intro hq he) (Fp.disj_inBlock_of_ne (by decide))
  refine (hw.in_frame hds hargs (by simp [Mem.Live]; omega)).seq_le le_rfl fun μ hfr h => ?_
  obtain ⟨hp, stored⟩ := h
  have hscale : μ.store.get 9 0 = some s := by
    rw [hfr.get_eq ?_]
    · exact hs
    · simp [Fp.blocks, Store.inBlock]
  have hmat := stored.matrix_read
  simp only [Nat.mul_zero, Nat.add_zero] at hmat
  have packed (B : Matrix (Fin n) (Fin n) (ℝ × ℝ)) :
      matrixWords (decodeMatrix id B) = (EntryCodec.pair ℝ).packFinMatrix B := rfl
  rw [← packed] at hmat
  refine ((automaticRescale_writes hMul hscale (by decide)
    (show HoldsMatrix (3, 0) _ μ.store from hmat)
    (by simpa using stored.values_read) (by rwa [hfr.len_eq])).in_frame hrs hrargs
      (by simp [Mem.Live, hfr.length_eq]; omega)).mono (by fp_sub) ?_
  intro ν _ ⟨hout, hpos⟩
  exact ⟨hout, hpos.trans hp⟩

/-- The in-place division converts the stored loaded matrix to its binary-scale normalization. -/
theorem automaticNormalize_writes {Op Tst : Type} [Has ParameterOp Op]
    {I : Interp Op Tst ℝ}
    (hDiv : I.IsFn .total (Has.inj (ParameterOp.binary .div))
      (.bin fun u v => some (u / v)) AnyOperands)
    {n : ℕ} {τ : Tape ℝ} {m : Mem ℝ} {s : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : HoldsMatrix (7, 0) A m.store) (hs : m.store.get 9 0 = some s)
    (hr : 2 * (n * n) ≤ m.store.len 7) :
    Writes .total I τ (parameterMapWithWord .div false)
      (Env.frame [2 * (n * n)] [(7, 0), (9, 0)]) (Store.inBlock 7 0 (2 * (n * n)))
      (fun ν => HoldsMatrix (7, 0) (FrobeniusScaling.normalized s A) ν.store ∧
        ν.pos = m.pos) m := by
  have hw := Store.holdsVec_of_readBlock hA
  have heq := Option.some.inj ((Store.holdsVec_iff_readBlock.mp hw).symm.trans hA)
  refine (parameterMapWithWord_writes (x := (7, 0)) (scalar := (9, 0)) hDiv false
    (by decide) hw hs (by simpa)).mono le_rfl ?_
  intro ν _ ⟨hvec, hp⟩
  refine ⟨?_, hp⟩
  change ν.store.readBlock 7 0 (2 * (n * n)) = some (matrixWords _)
  rw [matrixWords_normalized, ← heq, List.map_map]
  exact Store.holdsVec_iff_readBlock.mp hvec

/-- The nonzero arm of the automatic solver, extracted from the counted program tree. -/
def automaticNonzeroBody {Op Tst : Type} [Has ParameterOp Op] [Has ScalarOp Op]
    [Has IndexOp Op] [Has MatrixOp Op] [Has SampleOp Op] [Has CmpTst Tst] [Has IdxTst Tst] :
    Stmt Op Tst :=
  match (automaticBisectionProgram (Op := Op) (Tst := Tst)).body with
  | .alloc _ (.alloc _ (.alloc _ (.alloc _ (.alloc _
      (.seq _ (.seq _ (.seq _ (.seq _ (.ite _ _ _ _ arm))))))))) => arm
  | _ => .skip

/-- In the nonzero arm, division by the stored scale, reading the bounded integer parameters,
the solve, and scaling the eigenvalues realize the selected word algorithm. -/
theorem automaticNonzero_writes {Op Tst : Type} [Has ParameterOp Op] [Has ScalarOp Op]
    [Has IndexOp Op] [Has MatrixOp Op] [Has SampleOp Op] [Has CmpTst Tst] [Has IdxTst Tst]
    (M : Machine ℝ) (mm : MatMulMap (ℝ × ℝ)) (qr : QRMap (ℝ × ℝ))
    {I : Interp Op Tst ℝ} {round : ℝ → ℝ} (hc : ParameterContracts I round)
    (hS : IsScalar M I) (hL : DimensionLiterals M I) (hC : IsCmp id I)
    [Sign.HasCachedSquare mm I]
    (hMM : IsMatrixMul (EntryCodec.pair ℝ) mm I) (hQR : IsMatrixQR (EntryCodec.pair ℝ) qr I)
    (hQ : IndexQueries id I) (hSample : IsSample I)
    {n a b L c : ℕ} {τ : Tape ℝ} {m : Mem ℝ} {s eps beta : ℝ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hLit : IsExactNatLit id M (max n 4)) (hlive : 9 < m.store.length)
    (hA : HoldsMatrix (7, 0) A m.store) (hr : 2 * (n * n) ≤ m.store.len 7)
    (hPar : m.store.readBlock 5 0 3 = some [1, eps, beta]) (hs : m.store.get 9 0 = some s)
    (hDepth : m.store.get 6 0 = some (L : ℝ)) (hSteps : m.store.get 6 1 = some (c : ℝ))
    (hlCap : L ≤ n + a + 20) (hcCap : c ≤ 8 * a + 16 * n + 4 * b + 200)
    (hq : 2 * (n * n) ≤ m.store.len 3) (he : n ≤ m.store.len 4) :
    let B := (FrobeniusScaling.normalized s A).map fun z => (z.re, z.im)
    let H := tapeMachine M id mm qr n m.pos τ
    let result := eigh H c L B 1 eps beta
      (eighSlotTree H n c 1 beta 0 0 (EighNode.mk n B 1 eps L))
    Writes .total I τ automaticNonzeroBody
      ⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩
      (Store.inBlock 7 0 (2 * (n * n)) ⊔ Fp.blocks [(3, 0), (4, 0)] [2 * (n * n), n])
      (fun ν => automaticResult n ν = some (decodeMatrix id result.1, fun i => s * result.2 i) ∧
        ν.pos = m.pos + (L + 1) * levelSampleSize n) m := by
  dsimp only
  unfold automaticNonzeroBody
  refine ((automaticNormalize_writes (hc (.binary .div)) hA hs hr).in_frame
    rfl rfl (by simp [Mem.Live]; omega)).seq fun μ hfr ⟨hB, hp⟩ => ?_
  apply automaticLimits_writes (n := n) (a := a) (b := b) hQ.unsigned rfl rfl rfl rfl
    ((hfr.get_eq (by simp [Store.inBlock])).trans hDepth)
    ((hfr.get_eq (by simp [Store.inBlock])).trans hSteps) hlCap hcCap
  have hw := automaticSolveRescale_writes M mm qr hS hL hC hMM hQR hQ hSample (hc (.binary .mul))
    (m := μ) (τ := τ) (L := L) (c := c)
    ((FrobeniusScaling.normalized s A).map fun z => (z.re, z.im))
    (ρ := (⟨[n, a, b, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩ : Env).pushIdx L |>.pushIdx c)
    (ds := [.var 0, .var 8, .var 9])
    (args := [⟨7, .const 0⟩, ⟨5, .const 0⟩, ⟨3, .var 6⟩, ⟨4, .var 7⟩])
    (rs := [.var 0]) (rargs := [⟨4, .var 7⟩, ⟨9, .const 0⟩])
    rfl rfl rfl rfl hLit (by rwa [hfr.length_eq]) hB
    (hfr.keep (Store.readsOnly_readBlock 5 0 3 _) (Fp.disj_inBlock_of_ne (by decide)) hPar)
    ((hfr.get_eq (by simp [Store.inBlock])).trans hs)
    (by rwa [hfr.len_eq]) (by rwa [hfr.len_eq])
  simpa only [hp] using hw

end NLAlib.SpectralBisection
