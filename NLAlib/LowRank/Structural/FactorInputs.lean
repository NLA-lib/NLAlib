/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.LowRank.Structural.GaussianFactors
public import NLAlib.Matrix.Factorizations.SpectralModel
public import NLAlib.Ops.FiniteCertificate
public import NLAlib.Ops.Manifest

/-!
# Input layouts for factored oracle programs

The operator is always unstored. Supplied sketches are packed column by column.
A tape program reserves only the factor output.

## Main results

* `NLAlib.LowRank.FactorInputs.two_ready` recovers both packed sketches and the output capacity.
-/

@[expose] public section

namespace NLAlib.LowRank.FactorInputs

open Ops Ops.RealKernels Oracle

/-- A rectangular matrix of real cells. -/
abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

variable {r : ℕ} (m n l a p w : (Fin r → ℕ) → ℕ)

private theorem packed {u v : ℕ} {s : Mem ℝ} {b : ℕ} {X : Mat u v}
    (h : s.store[b]? = some (((EntryCodec.scalar ℝ).packFinMatrix X).map some)) :
    Stored s b 0 X := by
  apply Store.readBlock_eq_some_iff.mpr
  refine ⟨by simp [Nat.mul_comm], fun j _ => ?_⟩
  simp [Store.get, h, List.getElem?_map]
  cases ((EntryCodec.scalar ℝ).packFinMatrix X)[j]? <;> rfl

/-- Hidden matrix with 0 supplied sketches and space for both factors. -/
noncomputable abbrev tape (ok : (d : Fin r → ℕ) → Mat (m d) (n d) → Prop)
    (zero : ∀ d, ok d 0) : Inputs ℝ r 1 where
  valid _ := True
  In d := Mat (m d) (n d)
  accepts d x := ok d (id x)
  slot d := ![.blank (m d * w d + w d * n d)]
  Unstored d := Mat (m d) (n d)
  unstored _ := id
  faithful _ _ _ hu _ := hu
  admitted := ⟨0, trivial⟩
  inhabited d _ := ⟨0, zero d⟩

/-- The initial slots supply the packed sketches and exactly the required capacity. -/
theorem tape_ready {ok : (d : Fin r → ℕ) → Mat (m d) (n d) → Prop}
    {zero : ∀ d, ok d 0} (d : Fin r → ℕ) (x : (tape m n w ok zero).In d) :
    let s := (tape m n w ok zero).memory d x
    s.store.len 0 = m d * w d + w d * n d := by
  exact List.length_replicate

/-- Hidden matrix with 1 supplied sketches and space for both factors. -/
noncomputable def one (ok : (d : Fin r → ℕ) → Mat (m d) (n d) → Prop)
    (zero : ∀ d, ok d 0) : Inputs ℝ r 2 where
  valid _ := True
  In d := Mat (m d) (n d) × Mat (n d) (l d)
  accepts d x := ok d (Prod.fst x)
  slot d := ![.stored (Codec.matrix (EntryCodec.scalar ℝ) (n d) (l d)) Prod.snd,
    .blank (m d * w d + w d * n d)]
  Unstored d := Mat (m d) (n d)
  unstored _ := Prod.fst
  faithful _ _ _ hu h := Prod.ext hu
    ((Codec.matrix (EntryCodec.scalar ℝ) _ _).encode_injective (Option.some.inj (h 0)))
  admitted := ⟨0, trivial⟩
  inhabited d _ := ⟨(0, 0), zero d⟩

/-- The initial slots supply the packed sketches and exactly the required capacity. -/
theorem one_ready {ok : (d : Fin r → ℕ) → Mat (m d) (n d) → Prop}
    {zero : ∀ d, ok d 0} (d : Fin r → ℕ) (x : (one m n l w ok zero).In d) :
    let s := (one m n l w ok zero).memory d x
    Stored s 0 0 x.2 ∧
    s.store.len 1 = m d * w d + w d * n d := by
  refine ⟨packed rfl, ?_⟩
  exact List.length_replicate

/-- Hidden matrix with 2 supplied sketches and space for both factors. -/
noncomputable def two (ok : (d : Fin r → ℕ) → Mat (m d) (n d) → Prop)
    (zero : ∀ d, ok d 0) : Inputs ℝ r 3 where
  valid _ := True
  In d := Mat (m d) (n d) × Mat (n d) (l d) × Mat (a d) (p d)
  accepts d x := ok d (Prod.fst x)
  slot d := ![.stored (Codec.matrix (EntryCodec.scalar ℝ) (n d) (l d)) (fun x => x.2.1),
    .stored (Codec.matrix (EntryCodec.scalar ℝ) (a d) (p d)) (fun x => x.2.2),
    .blank (m d * w d + w d * n d)]
  Unstored d := Mat (m d) (n d)
  unstored _ := Prod.fst
  faithful _ _ _ hu h := Prod.ext hu (Prod.ext
    ((Codec.matrix (EntryCodec.scalar ℝ) _ _).encode_injective (Option.some.inj (h 0)))
    ((Codec.matrix (EntryCodec.scalar ℝ) _ _).encode_injective (Option.some.inj (h 1))))
  admitted := ⟨0, trivial⟩
  inhabited d _ := ⟨(0, 0, 0), zero d⟩

/-- The initial slots supply the packed sketches and exactly the required capacity. -/
theorem two_ready {ok : (d : Fin r → ℕ) → Mat (m d) (n d) → Prop}
    {zero : ∀ d, ok d 0} (d : Fin r → ℕ) (x : (two m n l a p w ok zero).In d) :
    let s := (two m n l a p w ok zero).memory d x
    Stored s 0 0 x.2.1 ∧ Stored s 1 0 x.2.2 ∧
    s.store.len 2 = m d * w d + w d * n d := by
  refine ⟨packed rfl, packed rfl, ?_⟩
  exact List.length_replicate

end NLAlib.LowRank.FactorInputs
