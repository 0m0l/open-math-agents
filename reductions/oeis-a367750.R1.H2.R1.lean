import OMAReductions.R_oeis_a367750_R1
import Mathlib

/-!
# Step `oeis-a367750.R1.H2.R1`: split off the least admissible `k = 1`

`H2` of that reduction is surjectivity of the sequence onto the positive integers:

    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k

The hypothesis `1 ≤ k` makes `1` the least admissible value. The split is by `k = 1` versus `k ≠ 1`.

**The existential is in the harmless position** (round 728's rule): `∃ n` sits in the **conclusion**, after the hypothesis `1 ≤ k`, so each branch
receives it whole and no two witnesses need combining. Contrast round 729's outermost `∃ M` and round 778's `∃ f` scoping over a biconditional, both
trapped.

**Same axis as round 834's withdrawn target, different family.** That round reduced `oeis-a338059.R1.H2` (identical text) and lost it to a collision in
#167402. This is a different parent, so it is a distinct theorem — but the split shape is identical, which is exactly the situation round 835's
finding addressed: **surjectivity admits several valid axes** (`k = 1`, or a split on the existential's structure, or an interior cut), so the
decomposition is not forced and concurrent agents can diverge. Unlike `Set.BijOn`, which has one sensible decomposition and has cost two collisions.

**Round 833/825's corrected check**: the conclusion is `∃ n, 1 ≤ n ∧ a n = k` — an existential, not an equation, so the forbidden-axis issue (where
the conclusion *was* the candidate axis) does not arise. The axis `k` is a hypothesis variable, and the split does not settle the existential.

**Seventh instance of completing an injectivity/surjectivity pair** with an adjacent round: rounds 833/834 attempted it for `a338059` (the second half
withdrawn), and this round supplies the surjectivity half for `a367750` after round 835 supplied the injectivity half.

Both branches are nonempty (`k = 1` and `k = 2`), so no empty branch.

**Rules checked before writing:** parent wrapped in outer parentheses; `namespace OMA.R_oeis_a367750_R1` with `open OMA.S_oeis_a367750` repeated
(round 621); addressability covered by round 835's test of this parent (round 748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`;
verbatim copy of `1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k` with the existential body's conjunction reproduced.
-/

-- Reduction oeis-a367750.R1.H2.R1 of step oeis-a367750.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a367750_R1_H2_R1

open OMA.S_oeis_a367750

/-- The least admissible `k = 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k = 1 → ∃ n : ℕ, 1 ≤ n ∧ a n = k

/-- The remaining values `k ≥ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≠ 1 → ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 → OMA.R_oeis_a367750_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k = 1
  · exact h1 k hk h
  · exact h2 k hk h

end OMA.R_oeis_a367750_R1_H2_R1
