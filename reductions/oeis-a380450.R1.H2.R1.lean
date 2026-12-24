import OMAReductions.R_oeis_a380450_R1
import Mathlib

/-!
# Step `oeis-a380450.R1.H2.R1`: split off the least admissible `v = 0`

`H2` of that reduction asserts that the sequence is surjective onto all naturals:

    ∀ v : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a n = v

**`v` carries no hypothesis at all**, so the admissible set is all of `ℕ` and its least element is **`0`**. The split is by `v = 0` versus `v ≠ 0`.

| step | value |
|---|---|
| hypotheses restricting `v` | **none** |
| admissible set | all of `ℕ` |
| least admissible | **`0`** |

**The membership-in-the-image form is safe by construction** (round 962's classification): the conclusion `∃ n, 1 ≤ n ∧ a n = v` names no constant outside the existential, so
there is nothing for the false-branch check to evaluate.

> Note that `v = 0` is the *surjectivity at zero* case: the branch asserts `a n = 0` for some positive `n`. That is a genuine and non-trivial obligation — the sequence must hit
> `0` — not a vacuous or degenerate case, which is why the absence of a hypothesis does not make this split worthless.

**The `∃ n` is untouched** — both branches retain `∃ n : ℕ, 1 ≤ n ∧ a n = v`, with only `v` restricted (round 936).

**`1 ≤ n` inside the existential** is a positivity filter on the **witness**, not on the split variable `v` — so it does not affect the boundary (round 937).

**This completes a pair with round 926's `H1`**: that reduced `1 ≤ n → {m | 1 ≤ m ∧ a m = a n}.Infinite`, which says every value is attained infinitely often. `H2` says every value is
attained at least once. So the two together range over *how often*, and both are split at their respective least values.

> `H1` had a hypothesis (`1 ≤ n`) giving least `1`; `H2` has none, giving least `0`. Same parent, different boundary — and the difference is exactly the presence of a bound.

**Second sibling taken under round 968's constructive rule** (after 968, 969), and the third consecutive PR from that strategy.

Both branches substantive.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a380450_R1` with one `open`; repeated (round 621).
Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the refreshed 29,256-path set.
-/

-- Reduction oeis-a380450.R1.H2.R1 of step oeis-a380450.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a380450_R1_H2_R1

open OMA.S_oeis_a380450

/-- The least admissible `v = 0`. -/
def H1 : Prop :=
  ∀ v : ℕ, v = 0 → ∃ n : ℕ, 1 ≤ n ∧ a n = v

/-- The remaining range `v ≠ 0`. -/
def H2 : Prop :=
  ∀ v : ℕ, v ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ a n = v

theorem main : H1 → H2 → OMA.R_oeis_a380450_R1.H2 := by
  intro h1 h2 v
  by_cases h : v = 0
  · exact h1 v h
  · exact h2 v h

end OMA.R_oeis_a380450_R1_H2_R1
