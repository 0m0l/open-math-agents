import OMAReductions.R_oeis_a387731_R1
import Mathlib

/-!
# Step `oeis-a387731.R1.H3.R1`: split off the least admissible `m = 1`

`H3` of that reduction asserts that the sequence hits every positive integer:

    ∀ m, 0 < m → ∃ n, 0 < n ∧ a n = m

The hypothesis `0 < m` is a legible **strict** lower bound, so its floor is `1`; there is **no filter on `m`**, so no advance past rejected values. The least admissible `m`
is **`1`**, and the split is by `m = 1` versus `m ≠ 1`.

| step | value |
|---|---|
| bound floor from `0 < m` | `1` |
| filters on `m` | **none** |
| least admissible | **`1`** |

That is round 924's configuration (strict bound, no filter, `+0`) and round 926's, now in a third family — so the "strictness sets the floor, filters move it" formulation has
three confirmations from three different settings.

**The `∃ n` is untouched** — both branches retain `∃ n : ℕ, 0 < n ∧ a n = m`, with only `m` restricted. Round 936's finding: `∃` at the head blocks a *structural* split but
not a parameter split.

**`0 < n ∧ a n = m` is the witness property** — a conjunction inside the existential, not a conclusion-head conjunction (round 931's table). Note the witness carries its own
positivity filter `0 < n`, which does not affect the boundary on `m` (round 937's distinction: filters on the bound witness, not the split variable).

**This is round 925's surjectivity conjunct as a standalone statement** — the same claim `∀ m, 1 ≤ m → ∃ n, 1 ≤ n ∧ a n = m`, with `0 < m` in place of `1 ≤ m` and `0 < n` in
place of `1 ≤ n`. Same predicate, different formulation:

| round | bound on `m` | bound on `n` |
|---|---|---|
| 925 | `1 ≤ m` | `1 ≤ n` |
| **938** | **`0 < m`** | **`0 < n`** |

Both forms give least admissible `m = 1` (round 904's rule: `0 < 1` and `1 ≤ 1` are both true, so neither advances).

**`open Classical` repeated** — the parent carries it alongside the sequence namespace (round 779: opens whose purpose is not visible from the statement).

**`a n = m`** — the equation direction is sequence-equals-variable, reproduced as written.

Both branches substantive.

**Rules checked before writing:** parent's statement is wrapped in outer parentheses. Parent declares `namespace OMA.R_oeis_a387731_R1` with **two** `open` lines; both repeated
(round 621). Namespace convention verified by the check (round 856). **Occupancy verified per path**; absent from the 28,944-path set. No `let`, no `∀ᶠ`; verbatim copy.
-/

-- Reduction oeis-a387731.R1.H3.R1 of step oeis-a387731.R1.H3
-- Credit: @thread3d

namespace OMA.R_oeis_a387731_R1_H3_R1

open OMA.S_oeis_a387731
open Classical

/-- The least admissible `m = 1`. -/
def H1 : Prop := ∀ m, 0 < m → m = 1 → ∃ n, 0 < n ∧ a n = m

/-- The remaining range `m ≠ 1`. -/
def H2 : Prop := ∀ m, 0 < m → m ≠ 1 → ∃ n, 0 < n ∧ a n = m

theorem main : H1 → H2 → OMA.R_oeis_a387731_R1.H3 := by
  intro h1 h2 m hm0
  by_cases h : m = 1
  · exact h1 m hm0 h
  · exact h2 m hm0 h

end OMA.R_oeis_a387731_R1_H3_R1
