import OMAReductions.R_oeis_a234346_R1
import Mathlib

/-!
# Step `oeis-a234346.R1.H2.R1`: split off the least admissible `a = 2`

`H2` of that reduction asserts infinitude of a set for all `a > 1`:

    ∀ a : ℕ, 1 < a → (S a).Infinite

The hypothesis `1 < a` is a legible lower bound, strict, so its least element is **`2`**. The split is by `a = 2` versus `a ≠ 2`.

**The bound variable is named `a`**, which is unusual and hazardous in this lane: 40+ of the worked targets use `a` as a **sequence symbol** (`a n`, `a (n-1)`, `OeisA….a n`).
Here `a` is an ordinary natural-number variable, and `S a` applies a set-valued function to it. There is no `a n` anywhere in the statement, so the two usages cannot be
confused *in this file* — but the naming is the reverse of the common convention and the copy had to be checked for it.

That is the round-804 variable-name hazard in a new form: there the risk was two different names for the same thing; here it is **one name with two possible
interpretations across the repository**.

**The conclusion `(S a).Infinite` is a set property, not a relation or connective** — so per round 889's taxonomy no structural split is available, and the parameter
split is the only option.

**`.Infinite` here is `Set.Infinite`** applied to `S a`, a *predicate on a set*, not a filter construction. Earlier scans excluded any statement containing the token
`Infinite` because `Filter`-based statements (`∀ᶠ`, `Infinite` as a filter) are not splittable on a parameter; that exclusion was over-broad for this form. Noting it because
it is the fifth filter over-suppression this session (rounds 741, 870, 885, and twice in this round's scan).

**The parent declares `open OMA.S_oeis_a234346`** and no other opens; repeated below (round 621 — `S` unqualified).

**Occupancy verified per path**; absent from the 28,705-path set.

Both branches are nonempty (`a = 2` and `a = 3`), so neither is empty.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a234346_R1` with the single open; namespace convention verified by the check (round 856). No `let`,
no `∀ᶠ`; verbatim copy of `1 < a → (S a).Infinite`.
-/

-- Reduction oeis-a234346.R1.H2.R1 of step oeis-a234346.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a234346_R1_H2_R1

open OMA.S_oeis_a234346

/-- The least admissible `a = 2`. -/
def H1 : Prop :=
  ∀ a : ℕ, 1 < a → a = 2 → (S a).Infinite

/-- The remaining range `a ≠ 2`. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 < a → a ≠ 2 → (S a).Infinite

theorem main : H1 → H2 → OMA.R_oeis_a234346_R1.H2 := by
  intro h1 h2 a h1a
  by_cases h : a = 2
  · exact h1 a h1a h
  · exact h2 a h1a h

end OMA.R_oeis_a234346_R1_H2_R1
