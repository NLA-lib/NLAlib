# Counted loops with a data-dependent exit

The Shah driver has a stored tolerance and failure probability. A loop can count the
doublings required by a comparison, release its temporary buffer and supply that count
as an integer dimension to the next stage. No input promises how many tests will run.

## Objects and scope

In `NLAlib/Ops/Adaptive.lean`, `AdaptiveStmt Op Tst` extends fixed bounded blocks with
sequencing, conditional control, scoped buffers and indexed while loops. The loop body
and its continuation each see the appended iteration count. A scoped search uses an
ordinary initializer and step inside temporary storage and releases it before the
continuation. The count is available there even after the temporary buffer is gone.
`AdaptiveProgram Op Tst r b` fixes one such tree for every input of its arity.

`Control.whileDo` executes a guard in a fixed environment and returns memory. The new
continuation needs an integer result even on machines whose scalar arithmetic rounds.
A loop with index-independent guard and step can still use `WhileLoop.control`.
The bridge uses `Reference.While` with a strict spare test, so a capped exit alone
cannot certify a successful unbounded search. Searches and ordinary while loops use
the same counted evaluator. Bounded blocks use `Reference.instrumented`, allocations
use `Reference.allocated` and `Reference.released`, and the format check follows the
existing signature rules. Mathlib was searched for a corresponding counted interpreter
with these storage and query operations. None was found.

## Interface and results

For a program `p : AdaptiveProgram Op Tst r b`, interpretation `I : Interp Op Tst K`,
resource model `R : ResourceModel Op Tst`, formats `fs : Fin b → StorageFormat`,
tape `τ : Tape K`, dimensions `d : Fin r → ℕ` and memory `m : Mem K`, the finite
simulator and execution predicate have these types.

```lean
p.execFor I R fs τ d m : ℕ → Option (Option (Reference.State Op Tst K))
p.Executes I R fs τ d m : Option (Reference.State Op Tst K) → Prop
```

An outer absent value means inconclusive unfolding, an inner absent value a source
fault. A finite result is witnessed by some depth, without passing the depth to the
algorithm. The simulator counts loop entry, every guard and its operand addresses,
each completed round and exit. A larger simulation depth adds no charges.
For `i j : ℕ` and `out : Option (Reference.State Op Tst K)` the central obligation is

```lean
(i ≤ j) → p.execFor I R fs τ d m i = some out →
  p.execFor I R fs τ d m j = some out
```

This gives uniqueness including faults, all counts, scratch and the returned memory.
Prove stability once for sequential composition and for loop iterations, then apply
these lemmas by induction on syntax. Total guarantees require existence of a
successful state satisfying the desired postcondition on every admitted input.
Consumers can use a decreasing measure on the full state. A probabilistic guarantee
must include return in the event it bounds. Static certificates for bounded programs
still apply to each embedded block. The layer models abstract natural indices. A
finite-word implementation would also need a bound on representable counters.

## Loop proof rules

`NLAlib/Ops/AdaptiveLoop.lean` proves the reusable decreasing-rank rule for nested
bodies. Its invariant and rank take both the current index and the counted state.
An enabled guard requires a successful body with smaller rank. A disabled guard
requires the continuation at that exact index to establish the postcondition.
For a shared `WhileLoop` that ignores its appended index, the counted rounds and
`Control.Executes` have equivalent successful memories. An always-true guard with
a total body exhausts every depth, while a failing guard gives a finite source fault.

## Running a program

The [executable entry point](../../NLAlib/Ops/AdaptiveExecution.lean) is
`p.simulate I R fs τ d m depth`. It returns a `Control.Result K`. The depth supplied
for simulation bounds the tests in each dynamic loop independently. The result
`p.simulate I R fs τ d m depth = p.runFor I R fs τ d m depth` holds even on faults and
exhaustion. The right-hand side projects the mathematical count-vector semantics.
To prove a public theorem, quantify over `p.Executes I R fs τ d m (some out)` with
the required predicates on `out`, so the depth stays internal to the proof.

The [control smoke checks](../../NLAlibTools/ControlRAMSmoke.lean) double a rational
in scoped scratch. At input $1/8$, three tests exhaust the simulator and the fourth
test returns the count three after freeing the scratch. Other cases cover a
zero-round return, an unreadable guard and a loop whose zero input never grows.
Run them with `lake build --wfail NLAlibTools.ControlRAMSmoke`.
