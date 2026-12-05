/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlib.Eigensolvers.ShiftedQR.Worklist
public import NLAlib.Ops.Profiles.ScalarInteger

/-!
# Shifted-QR range stacks in unsigned memory

The stack stores its count followed by pairs of interval starts and sizes. Initialization,
push and pop execute the worklist's source statements on unsigned registers and cells.

## Main definitions

* `NLAlib.ShiftedQR.IntegerWorklist.start` initializes the count and the root interval.
* `NLAlib.ShiftedQR.IntegerWorklist.push` and `NLAlib.ShiftedQR.IntegerWorklist.pop` update
  the persistent stack.
-/

@[expose] public section

namespace NLAlib.ShiftedQR.IntegerWorklist

open Ops

variable {V : StorageFormat → Type} {w : ℕ}

/-- Initialize the stack with one interval. Its buffer has at least `1 + 2 * capacity` words. -/
def start (P : ScalarInteger.Profile V w) (limits : KernelLimits)
    (tape : Tape (TypedMemory.Word V)) (capacity lo size : ℕ) (m : Mem (TypedMemory.Word V)) :=
  P.run (r := 3) (b := 1) ⟨stackInit⟩ (fun _ => IntegerMemory.indexFormat w)
    limits tape ![capacity, lo, size] m

/-- Push one interval onto the integer stack in buffer zero. A full stack rejects the push. -/
def push (P : ScalarInteger.Profile V w) (limits : KernelLimits)
    (tape : Tape (TypedMemory.Word V)) (capacity lo size : ℕ) (m : Mem (TypedMemory.Word V)) :=
  P.run (r := 3) (b := 1) ⟨rangePush⟩ (fun _ => IntegerMemory.indexFormat w)
    limits tape ![capacity, lo, size] m

/-- Pop the last interval from buffer zero into buffer one. Both buffers store unsigned words. -/
def pop (P : ScalarInteger.Profile V w) (limits : KernelLimits)
    (tape : Tape (TypedMemory.Word V)) (capacity : ℕ) (m : Mem (TypedMemory.Word V)) :=
  P.run (r := 1) (b := 2) ⟨rangePop⟩ (fun _ => IntegerMemory.indexFormat w)
    limits tape ![capacity] m

end NLAlib.ShiftedQR.IntegerWorklist
