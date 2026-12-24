import OMAReductions.R_oeis_a249949_R1
import Mathlib

/-!
# Step `oeis-a249949.R1.H1.R1`: split off the least admissible `k = 1`

`H1` of that reduction asserts that the sequence hits every positive integer:

    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a249949.a n = k

The hypothesis `1 ≤ k` is a legible **non-strict** lower bound, so its least element is **`1`**, with no filter on `k`. The split is by `k = 1` versus `k ≠ 1`.

| step | value |
|---|---|
| bound floor from `1 ≤ k` | `1` |
| filters on `k` | **none** |
| least admissible | **`1`** |

**Fourth instance of the surjectivity shape.** Each in a different family, each with the same analysis:

| round | family | outcome |
|---|---|---|
| 938 | `a387731` | **PR** |
| 939 | `a338059` | refused (#167402) |
| 941 | `a339607` | refused (parent already refused) |
| **942** | **`a249949`** | — |

So the shape's record before this attempt is 1 filed, 2 refused.

**A missing `open` line, handled correctly this time.** The parent declares only `namespace OMA.R_oeis_a249949_R1` — **no `open`** — so `a` must be written **fully
qualified** as `OMA.S_oeis_a249949.a`, exactly as the parent writes it. Adding an `open` and shortening to `a` would work but would not be the parent's text; omitting the
qualification entirely would produce `sorryAx` (round 939's failure).

So this round's three possible `open` errors are all avoided: no open to repeat, and the qualified name reproduced.

> Round 621's rule has a corollary worth stating: *if the parent has no `open`, then every name in the statement must be qualified in the child too* — the absence of an
> `open` is itself information.

**The `∃ n` is untouched** (round 936's rule).

**`1 ≤ n ∧ OMA.S_oeis_a249949.a n = k`** is the witness property, inside the existential.

Both branches substantive.

**Rules checked before writing:** parent's `def` is not wrapped in outer parentheses here (unlike recent targets) — reproduced as found. Parent declares `namespace
OMA.R_oeis_a249949_R1` with **no `open`**; nothing to repeat, and the qualified name used. Namespace convention verified by the check (round 856). **Occupancy verified per
path**; absent from the 28,944-path set.
-/

-- Reduction oeis-a249949.R1.H1.R1 of step oeis-a249949.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a249949_R1_H1_R1

/-- The least admissible `k = 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k = 1 → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a249949.a n = k

/-- The remaining range `k ≠ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≠ 1 → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a249949.a n = k

theorem main : H1 → H2 → OMA.R_oeis_a249949_R1.H1 := by
  intro h1 h2 k hk1
  by_cases h : k = 1
  · exact h1 k hk1 h
  · exact h2 k hk1 h

end OMA.R_oeis_a249949_R1_H1_R1
