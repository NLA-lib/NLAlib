/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapCellAccess
public import NLAlibTools.Fortran.SwapSource

/-!
# Executing the word exchanges in a DLASWP column strip

## Main results

* `cell_loop` follows the native signed K loop and its two writes to each selected column.
-/

@[expose] public section

namespace NLAlib.Fortran.RowSwaps

open Ops
variable {m n : Nat} {x : Call m n}

private theorem slI : Slot x "I" 0 := ⟨fun _ => rfl, rfl, by decide⟩
private theorem slP : Slot x "IP" 4 := ⟨fun _ => rfl, rfl, by decide⟩
private theorem slK : Slot x "K" 8 := ⟨fun _ => rfl, rfl, by decide⟩
private theorem slTemp : Slot x "TEMP" 10 := ⟨fun _ => rfl, rfl, by decide⟩

private theorem one_column (s : State m n) (i p : Fin m) (j : Fin n)
    (hi : s.reg 0 = some (.int (i.val + 1 : Nat))) (hp : s.reg 4 = some (.int (p.val + 1 : Nat)))
    (hk : s.reg 8 = some (.int (j.val + 1 : Nat))) (hlive : s.live) :
    ∃ t, Runs x Source.cells s t ∧
      t.a = entry (entry s.a i j (s.a p j)) p j (s.a i j) ∧
      ∀ l : Fin 12, l ≠ 10 → t.reg l = s.reg l := by
  let saved := s.put 10 (.real (s.a i j))
  let moved := {saved with a := entry s.a i j (s.a p j)}
  let out := {moved with a := entry moved.a p j (s.a i j)}
  have hsave : Runs x (.assign "TEMP" (.app "A" [.var "I", .var "K"])) s saved :=
    assign_runs slTemp (read_cell _ _ i j (read_reg slI hi) (read_reg slK hk))
  have keep (l : Fin 12) (hl : l ≠ 10) : saved.reg l = s.reg l :=
    Function.update_of_ne hl _ _
  have hmove : Runs x (.store "A" [.var "I", .var "K"] (.app "A" [.var "IP", .var "K"]))
      saved moved :=
    store_cell _ _ _ i j _ (read_reg slI ((keep _ (by decide)).trans hi))
      (read_reg slK ((keep _ (by decide)).trans hk))
      (read_cell _ _ p j (read_reg slP ((keep _ (by decide)).trans hp))
        (read_reg slK ((keep _ (by decide)).trans hk)))
  have hback : Runs x (.store "A" [.var "IP", .var "K"] (.var "TEMP")) moved out :=
    store_cell _ _ _ p j _ (read_reg slP ((keep _ (by decide)).trans hp))
      (read_reg slK ((keep _ (by decide)).trans hk))
      (read_reg slTemp (show saved.reg 10 = _ by simp [saved, State.put]))
  have hl : saved.live := (keep _ (by decide)).trans hlive
  exact ⟨out,seq_runs hsave hl (seq_runs hmove hl hback),rfl,keep⟩

/-- A native `DO K` loop exchanges the rows at every column in the strip and preserves
every other word and register apart from the loop index and the scalar temporary. -/
theorem cell_loop (x : Call m n) (s : State m n) (i p : Fin m) (b w : Nat)
    (first last : Expr) (ha : Reads x s first (.int (b + 1 : Nat)))
    (hz : Reads x s last (.int (b + w : Nat))) (hw : b + w ≤ n)
    (hi : s.reg 0 = some (.int (i.val + 1 : Nat))) (hp : s.reg 4 = some (.int (p.val + 1 : Nat)))
    (hlive : s.live) (hne : i ≠ p) :
    ∃ t, Runs x (.range "K" first last (.int 1) Source.cells) s t ∧
      t.a = columns s.a (Equiv.swap i p) b (b + w) ∧
      ∀ l : Fin 12, l ≠ 8 → l ≠ 10 → t.reg l = s.reg l := by
  let σ := Equiv.swap i p
  let P := fun k (t : State m n) => t.a = columns s.a σ b (b + k) ∧
    ∀ l : Fin 12, l ≠ 8 → l ≠ 10 → t.reg l = s.reg l
  have hn := x.hint
  change max (n + 32) (max (m + 1) x.lda) ≤ 2147483647 at hn
  have init : P 0 s := ⟨by simp [σ], fun _ _ _ => rfl⟩
  have cnt : tripCount (↑(b + 1)) (↑(b + w)) 1 = some w := by
    simp only [tripCount, zero_lt_one, one_ne_zero, ↓reduceIte, Int.toNat_one, Nat.div_one]
    split <;> congr 1 <;> omega
  have awake (k : Nat) (t : State m n) (h : P k t) : t.live :=
    (h.2 11 (by decide) (by decide)).trans hlive
  obtain ⟨t, ht, ha', hre⟩ := range_runs "K" 8 slK first last (.int 1) (↑(b + 1)) (↑(b + w)) 1
    Source.cells w ha hz (read_int _ _ 1 (by decide)) (by omega) (by decide) cnt
    (by unfold doRadix; omega) (by intro k hk; simp only [Int.mul_one]; omega) P init
    (fun k _ t h => awake k t h) (by
      intro k hk t h
      let j : Fin n := ⟨b + k, by omega⟩
      let start := t.put 8 (.int ((b + 1 : Nat) + (k : Int) * 1))
      have stable (l : Fin 12) (hl : l ≠ 8) : start.reg l = t.reg l :=
        Function.update_of_ne hl _ _
      have hj : start.reg 8 = some (.int (j.val + 1 : Nat)) := by
        simp [start, State.put, j]
        omega
      obtain ⟨u, hr, hm, keep⟩ := one_column (x := x) start i p j
        ((stable _ (by decide)).trans ((h.2 _ (by decide) (by decide)).trans hi))
        ((stable _ (by decide)).trans ((h.2 _ (by decide) (by decide)).trans hp))
        hj ((stable _ (by decide)).trans (awake _ _ h))
      refine ⟨u,hr, ?_, fun l h8 h10 => (keep l h10).trans ((stable l h8).trans (h.2 l h8 h10))⟩
      rw [hm]
      change entry (entry t.a i j (t.a p j)) p j (t.a i j) = _
      rw [h.1]
      simp only [show b + k = j.val from rfl, columns_at_end]
      exact columns_entry s.a i p j b (by change b ≤ b + k; omega) hne)
  exact ⟨_,ht,ha', fun l h8 h10 => (Function.update_of_ne h8 _ _).trans (hre l h8 h10)⟩

end NLAlib.Fortran.RowSwaps
