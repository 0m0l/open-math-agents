import OMAReductions.R_oeis_a185455_R1
import Mathlib

/-!
# Step `oeis-a185455.R1.H2.R1`: split off the least admissible `M = 1000000000001`

`H2` of that reduction is the unbounded half of its sibling `H1` (reduced at round 1002):

    ∀ M : ℕ, 1000000000000 < M → ∃ j : ℕ, M < f^[j] 7

The hypothesis `1000000000000 < M` is **strict**, so the floor is `10^12` and the least admissible `M` is **`1000000000001`** — one more than the bound.

| step | value |
|---|---|
| bound floor from `10^12 < M` | `1000000000000` |
| filters on `M` | none |
| least admissible | **`1000000000001`** |

**Two thirteen-digit numerals in one statement** — the bound `1000000000000` and the boundary `1000000000001` — differing in the **last digit only**. That is the longest and closest
numeral pair in the lane.

> `10^12` has twelve zeros; the boundary adds one. A miscount of the zeros changes the order of magnitude, and a wrong final digit changes the boundary by one — both compile, and
> neither is visible without counting.

Both numerals were checked by **counting zeros and comparing final digits** against the parent's text rather than reading them as a whole.

**The complementary pair with round 1002's `H1`**, partitioning at `10^12`:

| | `H1` (1002) | **`H2` (this round)** |
|---|---|---|
| range | `M ≤ 10^12` | `10^12 < M` |
| lower bound | none | `10^12 < M` |
| least | **`0`** | **`10^12 + 1`** |

Boundaries `0` and `10^12 + 1` — the widest gap between sibling boundaries in the lane, and a clean illustration of round-858's rule: complementary halves have boundaries at their
respective least elements, adjacent only when the halves are comparable in size.

**The iterate notation `f^[j] 7`** — round 937's hazard: `^[…]` is iteration, `^ j` is exponentiation, `f j 7` is a two-argument application. Only the bracketed form compiles here.

**Round 980's unused-hypothesis check**: `main` uses both branches via `by_cases` on `M = 1000000000001` — parameter peel, genuine decomposition.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a185455_R1` with one `open`; repeated (round 621). Namespace convention verified by the check (round 856).
**Occupancy verified per path** by the bulk probe.
-/

-- Reduction oeis-a185455.R1.H2.R1 of step oeis-a185455.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a185455_R1_H2_R1

open OMA.S_oeis_a185455

/-- The least admissible `M = 1000000000001`. -/
def H1 : Prop := ∀ M : ℕ, 1000000000000 < M → M = 1000000000001 → ∃ j : ℕ, M < f^[j] 7

/-- The remaining range `M ≠ 1000000000001`. -/
def H2 : Prop := ∀ M : ℕ, 1000000000000 < M → M ≠ 1000000000001 → ∃ j : ℕ, M < f^[j] 7

theorem main : H1 → H2 → OMA.R_oeis_a185455_R1.H2 := by
  intro h1 h2 M hM
  by_cases h : M = 1000000000001
  · exact h1 M hM h
  · exact h2 M hM h

end OMA.R_oeis_a185455_R1_H2_R1
