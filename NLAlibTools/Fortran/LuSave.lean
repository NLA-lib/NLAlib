/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.LuStorage
public import NLAlibTools.Fortran.LuPhysical

/-!
# Physical pivot-log write for DGETF2

The first iteration stores the one-based JP in IPIV at its supplied base offset.
-/

@[expose] public section

namespace NLAlib.Fortran.Lu

open Ops LuRuntime

variable {m n : Nat}

private theorem active_save_word (x : Input m n) (s : State m n) (v : Int) :
    (x.active s).upd (4,x.offPiv) (.int v) = x.active {s with ipiv := some v} := by
  apply Layout.image_upd_of_word
  intro b k old
  by_cases hb : b = 4
  · subst b
    by_cases hk : k = x.offPiv <;> simp [Layout.word, Input.layout, hk]
  · rw [if_neg (by tauto)]
    unfold Layout.word
    split <;> first | rfl | contradiction

/-- The generated indexed store writes one-based JP to IPIV(1). The caller's pivot
offset may be nonzero, and no old pivot-log value needs to be initialized. -/
theorem active_save (x : Input m n) (s : State m n) (fn : FunctionBindings)
    (ext : Externals) (τ : Tape Value) (p : Fin (m + 1)) (hp : s.jp = some p) :
    Runs (interpretation dgetf2.toInterface ext (withFunctions dgetf2.toInterface fn)) τ x
      Source.save s
      {s with ipiv := some (p.val + 1)} := by
  unfold Runs Source.save
  let args : List Address := [(4, x.offPiv), (10, 0), (11, 0)]
  have ha : Operand.evalList x.env (dgetf2.inputs [.app "IPIV" [.var "J"], .var "JP"]) =
      some args := by
    conv => lhs; arg 2; cbv
    rfl
  change (some ([] : List Nat)).bind _ = _
  simp only [Option.bind_some, ha]
  change (interpretation _ _ _).callS _ [] args [(4,x.offPiv)] τ (x.active s) = _
  apply Interp.callS_eq_some_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  swap
  · have hw : (x.active s).write (4,x.offPiv) [.int (p.val + 1)] =
        some (x.active {s with ipiv := some (p.val + 1)}) := by
      rw [Mem.write_eq_some, Mem.updBlock_singleton, active_save_word]
      simp [Input.active, Layout.image, Input.layout, Store.len]
      have := x.piv_fits
      omega
    have hj : (x.active s).store.get 10 0 = some (.int 1) := by
      unfold Input.active
      rw [Layout.image_get]
      rfl
    have hpv : (x.active s).store.get 11 0 = some (.int (p.val + 1)) := by
      unfold Input.active
      rw [Layout.image_get]
      change s.jp.map _ = _
      rw [hp]; rfl
    let addr : String → Option Address := fun name =>
      [("IPIV", (4, x.offPiv)), ("J", (10, 0)), ("JP", (11, 0))].lookup name
    let read := withFunctions dgetf2.toInterface fn addr (x.active s)
    have haj : addr "J" = some (10, 0) := rfl
    have hap : addr "JP" = some (11, 0) := rfl
    have hJ : read (.var "J") = some (.int 1) := by
      simp [read, withFunctions, resolveActual, readExpr, haj, hj]
    have hJP : read (.var "JP") = some (.int (p.val + 1)) := by
      simp [read, withFunctions, resolveActual, readExpr, hap, hpv]
    have hs : elementAddress dgetf2.toInterface "IPIV" addr (4,x.offPiv)
        [.int 1] (x.active s) = some (4,x.offPiv) := by
      change some (4,x.offPiv + 0) = _
      simp
    have hnames : ([Expr.app "IPIV" [.var "J"], .var "JP"].flatMap
        (Expr.refs dgetf2.toInterface)).eraseDups = ["IPIV", "J", "JP"] := by cbv
    simp only [interpretation, hnames]
    change (([Expr.var "J"].mapM read).bind fun vs =>
      (elementAddress dgetf2.toInterface "IPIV" addr (4,x.offPiv) vs (x.active s)).bind fun a =>
        (read (.var "JP")).bind fun v => (x.active s).write a [v]) = _
    simp [hJ, hJP, hs, hw]
  · simp [args, Mem.Live, Input.active, Layout.image, Input.layout]
  · rw [x.active_shape, x.active_shape]

end NLAlib.Fortran.Lu
