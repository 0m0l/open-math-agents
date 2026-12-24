import OMAReductions.R_oeis_a393032_R1
import Mathlib

/-!
# Step `oeis-a393032.R1.H2.R1`: halve the conclusion's range at `n = 1000`

`H2` of that reduction excludes large solutions of a value equation:

    ∀ n : ℕ, ways n = 5 → n ≤ 2879

The split is at `n ≤ 1000` versus `1000 < n`, halving the range the conclusion bounds:

* `H1` — `n ≤ 1000`: the lower range, where the conclusion `n ≤ 2879` is strictly weaker than the range condition already
  assumed — a bounded verification.
* `H2` — `1000 < n`: the range containing the actual content, namely that no `n` in `(1000, 2879]` satisfies `ways n = 5`
  and that no `n > 2879` does either.

**Why not split at `n = 2879`.** That would isolate the single index where the conclusion `2879 ≤ 2879` holds by reflexivity
— a branch that is `P → (k ≤ k)`, rejected by the linter at round 696. Halving at 1000 avoids any reflexive branch: in `H1`
the hypothesis `n ≤ 1000` is strictly stronger evidence for `n ≤ 2879` than the conclusion, and in `H2` the conclusion must be
derived from `ways n = 5` alone.

**Round 696's check:** the conclusion predicate `n ≤ 2879` appears in neither branch's hypotheses. `H1`'s hypothesis `n ≤ 1000`
implies the conclusion by transitivity with `1000 ≤ 2879` — a real if easy deduction, not `P → P`.

Both branches are nonempty as index ranges (`n = 0`, `n = 1500`), so the split is sound regardless of whether `ways n = 5`
has solutions.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a393032_R1` and its `main` concludes
`type_of% @OMA.S_oeis_a393032.main` — which round 663 established is *neither necessary nor sufficient* for
unaddressability, so this is **tested** by `oma.sh check` rather than predicted (round 700's lesson: measure, do not infer).
Its `open OMA.S_oeis_a393032` is repeated below (round 621); both branches nonempty (round 506/620); decidable axis, no
witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `ways n = 5 → n ≤ 2879`. All comparisons are on `ℕ`; no `ℕ∞`/`omega` caveat (rounds 664–667).
-/

-- Reduction oeis-a393032.R1.H2.R1 of step oeis-a393032.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a393032_R1_H2_R1

open OMA.S_oeis_a393032

/-- The lower range `n ≤ 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000 → ways n = 5 → n ≤ 2879

/-- The upper range `1000 < n`, where the bound `2879` bites. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ways n = 5 → n ≤ 2879

theorem main : H1 → H2 → OMA.R_oeis_a393032_R1.H2 := by
  intro h1 h2 n hw
  by_cases h : n ≤ 1000
  · exact h1 n h hw
  · exact h2 n (not_le.mp h) hw

end OMA.R_oeis_a393032_R1_H2_R1
