import NLAlibTools.Fortran.Dgetrf2Panel
import NLAlibTools.Fortran.TrsmRoundedExample

/-! Exact and nearest-eighth panel calls on padded, offset views in one backing buffer. -/

open NLAlib NLAlib.Ops NLAlib.Fortran NLAlib.Fortran.Lu
open Ops.ScalarMatrix

namespace PanelFixture

private def machine : Machine ℚ :=
  { Solve.EighthExample.machine with add := fun x y => LuRuntime.eighth (x + y) }

/-- The common prefix columns are the packed pivoted left panel. The two following columns
contain A12 over A22; only these two columns may change. Padding has mixed sentinel values. -/
private def memory (c d : List ℚ) : Mem ℚ :=
  let pack := fun (xs : List ℚ) => xs.map some ++ [none, some 91]
  ⟨[[some 71], [some 37, none] ++ pack [4, 3/8, 1/2, -5/8, 3/4] ++
    pack [2, 3, 3/8, 7/8, -1/2] ++ pack c ++ pack d ++ [some 41], [none, some 53]], 17⟩

private def input := memory [5/8, 9/8, 2, 3/4, -5/4] [-7/8, 11/8, -3/4, 5/4, 7/8]

private def expectedExact :=
  memory [5/8, 57/64, 693/512, 185/512, -163/128] [-7/8, 109/64, -487/512, -403/512, 305/128]

private def expectedRounded := memory [5/8, 7/8, 5/4, 3/8, -11/8] [-7/8, 7/4, -1, -3/4, 19/8]

private def check (M : Machine ℚ) (want : Mem ℚ) : Bool := Id.run do
  let I : Interp ScalarOp Empty ℚ := Interp.ofFns M.fn
  let some actual := Dgetrf2Panel.run M I (fun _ _ => 0) 1 2 5 4 7 input | return false
  return actual.pos == want.pos && actual.store == want.store

-- Packed lists for the update: A21, then the newly rounded U12 and the original A22.
private def as : List ℚ := [1/2, -5/8, 3/4, 3/8, 7/8, -1/2]
private def bs : List ℚ := [5/8, 7/8, -7/8, 7/4]
private def cs : List ℚ := [2, 3/4, -5/4, -3/4, 5/4, 7/8]

private theorem within_real {a z : ℚ} (h : |z - a| ≤ (1 / 4 : ℚ) * |a|) :
    Computation.AbsRelErr (1 / 4) 0 (a : ℝ) (z : ℝ) := by
  unfold Computation.AbsRelErr
  rw [add_zero, abs_sub_comm]
  have hh := Rat.cast_le (K := ℝ) (p := |z-a|) (q := (1 / 4 : ℚ) * |a|)
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat] using hh.mpr h

private def leftWords (i : Fin 3) := vec (rowWords 3 2 as i)
private def rightWords (j : Fin 2) := vec ((bs.drop (j.val * 2)).take 2)
private def prodWord (i : Fin 3) (j : Fin 2) (q : ℕ) := machine.mul (leftWords i q) (rightWords j q)
private def sumWord (i : Fin 3) (j : Fin 2) := ScalarProducts.sumWord machine (leftWords i) (rightWords j)
private def rel (a z : ℚ) := |z - a| ≤ (1 / 4 : ℚ) * |a|
private instance (a z : ℚ) : Decidable (rel a z) :=
  inferInstanceAs (Decidable (|z - a| ≤ (1 / 4 : ℚ) * |a|))

-- The 12 products, their 12 additions and the six final subtractions have been checked at
-- the actual rounded operands. A physical run whose output matches the fixture cannot alone
-- establish these range assumptions.
private theorem rounded_range : UpdateRange machine ((↑) : ℚ → ℝ) (1 / 4) 3 2 2 as bs cs := by
  have steps : ∀ i j, ∀ q < 2,
      rel (leftWords i q * rightWords j q) (prodWord i j q) ∧
      rel (sumWord i j q + prodWord i j q) (sumWord i j (q + 1)) := by decide +kernel
  have subs : ∀ (i : Fin 3) (j : Fin 2),
      let c := vec cs (j.val * 3 + i.val)
      rel (c - sumWord i j 2) (machine.sub c (sumWord i j 2)) := by decide +kernel
  intro i j
  constructor
  · exact Rat.cast_zero
  · intro q hq
    refine ⟨?_, ?_⟩
    · simpa only [Rat.cast_mul, prodWord, leftWords, rightWords] using within_real (steps i j q hq).1
    · simpa only [Rat.cast_add, sumWord, prodWord, leftWords, rightWords, ScalarProducts.sumWord]
        using within_real (steps i j q hq).2
  · simpa only [Rat.cast_sub, sumWord, leftWords, rightWords] using within_real (subs i j)

private instance (v a z : ℚ) : Decidable (RoundWithin v a z) :=
  inferInstanceAs (Decidable (|z - a| ≤ v * |a|))

private instance (v : ℚ) (unit : Bool) (A : Nat → Nat → ℚ) (W : Nat → ℚ) (i : Nat) :
    Decidable (Solve.Simple.RowRange machine v unit A W i) := by
  have h : Solve.Simple.RowRange machine v unit A W i ↔ _ :=
    ⟨fun t => And.intro t.step t.quotient, fun t => ⟨t.1, t.2⟩⟩
  exact decidable_of_iff _ h.symm

open Dgetrf2Panel

private def layout : MatLayout := ⟨1, 2, 5, 4, 7⟩
private def blocks : Blocks layout :=
  ⟨!![4,2; 3/8,3], !![5/8,-7/8; 9/8,11/8],
   !![1/2,3/8; -5/8,7/8; 3/4,-1/2], !![2,-3/4; 3/4,5/4; -5/4,7/8]⟩

private theorem inputs : PanelInputs layout input blocks := by
  constructor
  · exact (by decide : 5 ≤ 7)
  · decide
  · decide +kernel
  all_goals unfold Represents; decide +kernel

-- The same allowance covers the triangular solve that produced the GEMM right operand.
private theorem solve_range : Solve.Simple.InRange machine (1/4) .lower
    (Solve.lower blocks.factor) blocks.rhs := by
  unfold Solve.Simple.InRange
  decide +kernel

private theorem panel_range : InRange machine (1/4) blocks := by
  refine ⟨solve_range, fun _ => ?_⟩
  have hl : words blocks.left = as := by decide +kernel
  have hx : words (blocks.horizontal machine) = bs := by decide +kernel
  have hc : words blocks.trailing = cs := by decide +kernel
  rw [hl, hx, hc, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  exact rounded_range

-- Specialize the physical source-pair theorem to the fixture with both local models discharged.
private theorem rounded_certificate :
    let X := blocks.horizontal machine
    ∃ out Z, run machine (Interp.ofFns machine.fn : Interp ScalarOp Empty ℚ)
        (fun _ _ => 0) 1 2 5 4 7 input = some out ∧ Output layout input out X Z ∧
      Solve.TriangularError (Solve.substitutionAllowance 2 (1/4)) (Solve.lower blocks.factor) blocks.rhs X ∧
      SchurError (1/4) blocks X Z :=
  run_standard machine (isScalar_ofFns machine _ (fun _ => rfl)) _
    inputs (by norm_num) (by norm_num) panel_range

end PanelFixture

open PanelFixture

def main : IO Unit := do
  unless check Tools.ratMachine expectedExact do
    throw (IO.userError "offset exact panel changed incorrect words")
  unless check machine expectedRounded do
    throw (IO.userError "offset rounded panel changed incorrect words")
  IO.println "Exact and rounded DGETRF2 panel calls passed on the padded 5-by-4 fixture."
