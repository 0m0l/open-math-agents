import OMAReductions.R_oeis_a380450_R1
import Mathlib

/-!
# Step `oeis-a380450.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction asserts that every value of `a` is attained infinitely often:

    ∀ n : ℕ, 1 ≤ n → {m : ℕ | 1 ≤ m ∧ a m = a n}.Infinite

The hypothesis `1 ≤ n` is a legible **non-strict** lower bound, so its least element is **`1`** — the bound itself, with no filter to advance past. The split is by
`n = 1` versus `n ≠ 1`.

**Zero adjustment, and the reason it is zero.** The rule is "take the bound, advance past every filter rejection". Here:

| step | value |
|---|---|
| bound floor from `1 ≤ n` | `1` |
| filters on `n` | **none** |
| least admissible | **1** |

That matches round 924's finding (strict bound, no filter, `+0`): the adjustment is set by the filters, not by the bound's strictness.

**The `∧` here is inside a set-builder, not at depth 0.** `{m : ℕ | 1 ≤ m ∧ a m = a n}` is the level set of `a n` restricted to positive indices, and `.Infinite` is asserted
of it. So there is no conjunction to split (round 889's head taxonomy: the conclusion's head is a set predicate, not `∧`).

> That distinction matters for selection: a scan that greps for `∧` will flag this statement as "has a conjunction to split", when the `∧` is a *member condition*, not a
> *conclusion structure*. Round 814's rule — match position at depth 0, not token presence — applies to conjunctions as much as to implications.

**`a n` appears on both sides** — as the indexed value inside the set and as `a m`'s target. So the split at `n = 1` fixes the level set to `{m | 1 ≤ m ∧ a m = a 1}`, and the
branch asserts that particular level set is infinite. The other branch ranges over all `n ≥ 2`.

**Both branches are substantive**: the `n = 1` branch is a specific claim about `a 1`'s level set, and the remainder is the general claim. Neither is vacuous — no filtering
hypothesis can exclude `n = 1`.

**The parent declares `open OMA.S_oeis_a380450`**; repeated below (round 621 — `a` unqualified).

**Occupancy verified per path**; absent. New family.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses, a single conjunct. Parent declares `namespace OMA.R_oeis_a380450_R1`; namespace
convention verified by the check (round 856). No `let`, no `∀ᶠ`; verbatim copy of `1 ≤ n → {m : ℕ | 1 ≤ m ∧ a m = a n}.Infinite`.
-/

-- Reduction oeis-a380450.R1.H1.R1 of step oeis-a380450.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a380450_R1_H1_R1

open OMA.S_oeis_a380450

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n = 1 → {m : ℕ | 1 ≤ m ∧ a m = a n}.Infinite

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≠ 1 → {m : ℕ | 1 ≤ m ∧ a m = a n}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a380450_R1.H1 := by
  intro h1 h2 n h1n
  by_cases h : n = 1
  · exact h1 n h1n h
  · exact h2 n h1n h

end OMA.R_oeis_a380450_R1_H1_R1
