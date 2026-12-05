/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.SwapFrame
public import Mathlib.Tactic.FinCases

/-!
# Resolving DLASWP operands and physical array accesses

The source interpreter reads only the addresses supplied to each generated operation.
A read expression can be used within a larger expression that supplies additional operands.
-/

@[expose] public section
namespace NLAlib.Fortran.RowSwaps
open Ops

variable {m n : Nat}

/-- Interface parsed from the pinned DLASWP source. -/
abbrev abi := dlaswp.toInterface

/-- Physical base of each source word, including the two caller offsets. -/
def Call.base (x : Call m n) (name : String) : Address :=
  (abi.slots.idxOf name, if name = "A" then x.offA else if name = "IPIV" then x.offP else 0)

private theorem names_eq : abi.slots = ["N","A","LDA","K1","K2","IPIV","INCX","I","I1","I2",
    "INC","IP","IX","IX0","J","K","N32","TEMP"] := rfl

private theorem operand_ok (x : Call m n) (extra : List Nat) (name : String)
    (h : name ∈ abi.slots) :
    (abi.operand name).eval (x.scope extra) = some (x.base name) := by
  rw [names_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst name <;> rfl

/-- Ordered, deduplicated names the lowering passes to an expression family. -/
def names (es : List Expr) := (es.flatMap (Expr.refs abi)).eraseDups

private theorem operand_list (x : Call m n) (extra : List Nat) (ns : List String)
    (h : ∀ n ∈ ns, n ∈ abi.slots) :
    Operand.evalList (x.scope extra) (ns.map abi.operand) = some (ns.map x.base) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, Operand.evalList_cons, operand_ok x extra n (h n (by simp)),
      ih (fun k hk => h k (by simp [hk])), Option.bind_some, Option.map_some]

theorem input_operands (x : Call m n) (extra : List Nat) (es : List Expr)
    (h : ∀ n ∈ names es, n ∈ abi.slots) :
    Operand.evalList (x.scope extra) (abi.inputs es) = some ((names es).map x.base) :=
  operand_list x extra _ h

theorem base_lookup {α β : Type} [DecidableEq α] (f : α → β) (ns : List α)
    {k : α} (h : k ∈ ns) : (ns.zip (ns.map f)).lookup k = some (f k) := by
  induction ns with
  | nil => simp at h
  | cons n ns ih =>
    by_cases he : k = n
    · subst k; simp
    · simp [List.lookup, show (k == n) = false from beq_eq_false_iff_ne.mpr he,
        ih (by simpa [he] using h)]

/-- Reading a source expression is invariant under the addition of unrelated input operands. -/
structure Reads (x : Call m n) (s : State m n) (e : Expr) (v : Value) : Prop where
  /-- Every referenced name has a storage slot. -/
  known : ∀ name ∈ e.refs abi, name ∈ abi.slots
  /-- Evaluation follows the scalar interpreter and the physical array address formulas. -/
  read : ∀ addr, (∀ name ∈ e.refs abi, addr name = some (x.base name)) →
    readExpr abi addr (x.mem s) e = some v

theorem Reads.atArgs {x : Call m n} {s : State m n} {e : Expr} {v : Value}
    (h : Reads x s e v) {es : List Expr} (he : e ∈ es) :
    readAt abi es ((names es).map x.base) (x.mem s) e = some v := by
  apply h.read
  intro k hk
  apply base_lookup
  simpa [names] using List.mem_flatMap.mpr ⟨e,he,hk⟩

theorem read_var {x : Call m n} {s : State m n} (name : String) {v : Value}
    (hn : name ∈ abi.slots)
    (h : (x.mem s).store.get (x.base name).1 (x.base name).2 = some v) :
    Reads x s (.var name) v := by
  refine ⟨by simpa [Expr.refs] using hn, ?_⟩
  intro addr ha
  simp only [readExpr, ha name (by simp [Expr.refs]), Bind.bind, Option.bind_some, h]

theorem read_int (x : Call m n) (s : State m n) (z : Int)
    (h : -2147483648 ≤ z ∧ z ≤ 2147483647) : Reads x s (.int z) (.int z) := by
  exact ⟨by simp [Expr.refs], fun _ _ => by simp [readExpr, checkedInteger, h]⟩

theorem read_binary {x : Call m n} {s : State m n} {e f : Expr} {a b c : Value}
    (n : String) (hd : abi.find? n = none) (he : Reads x s e a) (hf : Reads x s f b)
    (hop : applyOperator n [a, b] = some c) : Reads x s (.app n [e,f]) c := by
  have refs : (Expr.app n [e,f]).refs abi = e.refs abi ++ f.refs abi := by
    simp [Expr.refs, hd]
  constructor
  · rw [refs]; intro k hk; rcases List.mem_append.mp hk with h|h
    · exact he.known _ h
    · exact hf.known _ h
  · intro addr ha
    rw [refs] at ha
    simp [readExpr, List.mapM_cons, he.read addr (fun k h => ha k (List.mem_append_left _ h)),
      hf.read addr (fun k h => ha k (List.mem_append_right _ h)), hd, hop]

/-- Raw scratch state is read at its physical singleton word. -/
theorem Call.read_reg (x : Call m n) (s : State m n) (r : Fin 12) :
    (x.mem s).store.get (7+r.val) 0 = s.reg r := by
  fin_cases r <;> rfl

theorem Call.write_reg (x : Call m n) (s : State m n) (r : Fin 12) (v : Value) :
    (x.mem s).write (7+r.val,0) [v] = some (x.mem (s.put r v)) := by
  fin_cases r <;> rfl

theorem Call.shape_same (x : Call m n) (s t : State m n) :
    (x.mem s).store.shape = (x.mem t).store.shape := by
  simp [Call.mem, Call.caller, Store.shape]

theorem Call.live_names (x : Call m n) (s : State m n) (ns : List String)
    (h : ∀ k ∈ ns, k ∈ abi.slots) : (x.mem s).Live (ns.map x.base) := by
  rintro y hy
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
  have := List.idxOf_lt_length_of_mem (h k hk)
  change abi.slots.idxOf k < 19
  change abi.slots.idxOf k < 18 at this
  omega

theorem Call.write_entry (x : Call m n) (s : State m n) (i : Fin m) (j : Fin n) (v : ℚ) :
    (x.mem s).write (1,x.offA+(j.val*x.lda+i.val)) [.real v] =
      some (x.mem {s with a := entry s.a i j v}) := by
  rw [Mem.write_eq_some]
  · rw [Mem.updBlock_singleton]
    apply congrArg some
    exact congrArg (fun buf => (⟨(x.caller buf).store ++
      List.ofFn (fun r : Fin 12 => [s.reg r]), x.pos⟩ : Mem Value))
      (x.set_image s.a i j v)
  · change x.offA + (j.val*x.lda+i.val) + 1 ≤ (x.image s.a).length
    rw [View.image_length]
    exact x.ha i j

theorem Call.matrix_address (x : Call m n) (s : State m n) (addr : String → Option Address)
    (i : Fin m) (j : Fin n) (hld : addr "LDA" = some (2, 0)) :
    elementAddress abi "A" addr (1,x.offA)
      [.int (i.val+1 : Nat), .int (j.val+1 : Nat)] (x.mem s) =
      some (1,x.offA+(j.val*x.lda+i.val)) := by
  have hd : abi.find? "A" = some ⟨"A", .double, ["LDA", "*"], none, .inout⟩ := rfl
  have hl : (x.mem s).store.get 2 0 = some (.int x.lda) := rfl
  have hstride := x.hld
  have hi : (i.val : Int) + 1 ≤ x.lda := by omega
  have he : (j.val : Int) * x.lda + (i.val + 1) =
      ((j.val * x.lda + i.val + 1 : Nat) : Int) := by push_cast; ring
  suffices hh : ((j.val : Int) * x.lda + (i.val + 1)).toNat - 1 =
      j.val * x.lda + i.val by simpa [elementAddress, hd, hld, hl, hi] using hh
  rw [he, Int.toNat_natCast, Nat.add_sub_cancel]

end NLAlib.Fortran.RowSwaps
