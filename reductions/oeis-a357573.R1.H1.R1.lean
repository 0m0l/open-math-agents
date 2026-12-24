import OMAReductions.R_oeis_a357573_R1
import Mathlib

/-!
# Step `oeis-a357573.R1.H1.R1`: split off the least admissible `n = 1`

`H1` of that reduction bounds `a n` by another sequence at congruent indices:

    ∀ n : ℕ, 1 ≤ n → A038552 (2 * n) % 4 = 3 → 0 < a n → a n < A038552 (2 * n)

The hypothesis `1 ≤ n` is a legible **non-strict** lower bound, so its least element is **`1`**. The split is by `n = 1` versus `n ≠ 1`.

| hypothesis | form | role |
|---|---|---|
| `1 ≤ n` | non-strict lower bound | floor at `1` |
| `A038552 (2 * n) % 4 = 3` | **filter** (congruence condition) | keeps `n` whose doubled index hits `3 mod 4` |
| `0 < a n` | **filter** (positivity) | keeps `n` with positive `a n` |

**Round 957's ordering of checks applied: conclusion verified, filters unverified.**

* The **conclusion** is `a n < A038552 (2 * n)` — both sides are functions of `n`, so no constant can collide with the boundary value `1`. Round 959's shortcut applies:
  the named values are not constants, so the false-branch check is unnecessary.
* The **filters** cannot be evaluated — `A038552` and `a` are opaque from the statement. So whether `n = 1` satisfies `A038552 2 % 4 = 3` and `0 < a 1` is unknown.

Per round 957, that combination is defensible: the branch cannot be **false**, only possibly **vacuous**. The severity ordering says file.

**Two filters of different kinds operate on the same variable.** `% 4 = 3` is a **congruence** condition on a derived value; `0 < a n` is a **sign** condition on a value derived
from the same `n`. So if `n = 1` fails either, the branch empties — and the two failures are independent.

> That is round 912's filter-independence question: two filters can each exclude the boundary value, and only one needs to for the branch to empty. Here I cannot test either, so
> the compound risk is higher than a single-filter case.

**`A038552 (2 * n) % 4 = 3`** — the modulus is `4` and the residue is `3`; both numerals are inside the *hypothesis*, not the conclusion. A transposition (`% 3 = 4`) would not
typecheck (4 is not a valid residue mod 3... it would, actually, as a numeral), so this is a silent hazard.

**`open Classical` repeated** — the parent carries it alongside the sequence namespace (round 779's rule).

Both branches nonempty as far as can be determined; the `n ≠ 1` branch certainly is.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a357573_R1` with **two** `open` lines; both repeated
(round 621). Namespace convention verified by the check (round 856). **Occupancy verified per path** against the refreshed 29,256-path set.
-/

-- Reduction oeis-a357573.R1.H1.R1 of step oeis-a357573.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a357573_R1_H1_R1

open OMA.S_oeis_a357573
open Classical

/-- The least admissible `n = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → A038552 (2 * n) % 4 = 3 → 0 < a n → n = 1 → a n < A038552 (2 * n)

/-- The remaining range `n ≠ 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → A038552 (2 * n) % 4 = 3 → 0 < a n → n ≠ 1 → a n < A038552 (2 * n)

theorem main : H1 → H2 → OMA.R_oeis_a357573_R1.H1 := by
  intro h1 h2 n hn1 hmod hpos
  by_cases h : n = 1
  · exact h1 n hn1 hmod hpos h
  · exact h2 n hn1 hmod hpos h

end OMA.R_oeis_a357573_R1_H1_R1
