import OMAReductions.R_oeis_a067182_R1_H1_R1
import Mathlib

/-!
# Step `oeis-a067182…H1.R1.H2.R1`: split off the least admissible `q = 1`

`H2` of that reduction is a digit-sum inequality with two indices:

    ∀ q r : ℕ, 1 ≤ q → r < 300 → 256 ≤ r + 300 * q → Nat.fib r % 100 < 50 →
      digitSum (Nat.fib (r + 300 * q) / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤
        r + 300 * q + 92

Three of the four hypotheses carry legible constraints:

| hypothesis | form | supplies an axis? |
|---|---|---|
| `1 ≤ q` | lower bound on `q` | **yes — least element `1`** |
| `r < 300` | upper bound on `r` | yes — least element `0` |
| `256 ≤ r + 300 * q` | lower bound on a **compound** term | not cleanly — no single variable |
| `Nat.fib r % 100 < 50` | upper bound on a derived quantity | yes — but its least element is `0`, a degenerate split |

The cleanest axis is `q`, whose bound is a bare lower bound on a bare variable. The split is by `q = 1` versus `q ≠ 1`.

**Why `q` and not `r` or the compound bound.** `r < 300` is upper-only, so round 857/862's rule would give least element `0` — legitimate but the branch would be
"`r = 0`", and the hypothesis `256 ≤ r + 300 * q` then forces `q ≥ 1`, so the `r = 0` branch is *already* constrained by another hypothesis. The compound bound
`256 ≤ r + 300 * q` names no single variable, so it cannot be split on directly. `q ≥ 1` is the only constraint that is both simple and independent.

That is the first target where the choice among several legible bounds had to be made on grounds of **independence from the other hypotheses** rather than
legibility alone.

**`q` is the "outer" index** — it multiplies `300` in the compound term, so `q = 1` means `r + 300`, the smallest argument the compound bound admits.

**All four hypotheses repeated in both branches.**

Both branches are nonempty (`q = 1` and `q = 2`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a067182_R1_H1_R1` with `open OMA.S_oeis_a067182`, repeated below (round 621 —
`digitSum` unqualified). Namespace convention verified by the check (round 856's lesson). **Addressability tested, not inferred**: a new parent (round
748's per-parent rule). No `let`, no `Finite`/`Infinite`, no `∀ᶠ`; verbatim copy of the four-hypothesis chain and the three-term sum.
-/

-- Reduction oeis-a067182.R1.H1.R1.H2.R1 of step oeis-a067182.R1.H1.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a067182_R1_H1_R1_H2_R1

open OMA.S_oeis_a067182

/-- The least admissible `q = 1`. -/
def H1 : Prop :=
  ∀ q r : ℕ, 1 ≤ q → r < 300 → 256 ≤ r + 300 * q → Nat.fib r % 100 < 50 → q = 1 →
    digitSum (Nat.fib (r + 300 * q) / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤
      r + 300 * q + 92

/-- The remaining range `q ≠ 1`. -/
def H2 : Prop :=
  ∀ q r : ℕ, 1 ≤ q → r < 300 → 256 ≤ r + 300 * q → Nat.fib r % 100 < 50 → q ≠ 1 →
    digitSum (Nat.fib (r + 300 * q) / 100) + Nat.fib r % 10 + Nat.fib r % 100 / 10 ≤
      r + 300 * q + 92

theorem main : H1 → H2 → OMA.R_oeis_a067182_R1_H1_R1.H2 := by
  intro h1 h2 q r hq hr h256 hfib
  by_cases h : q = 1
  · exact h1 q r hq hr h256 hfib h
  · exact h2 q r hq hr h256 hfib h

end OMA.R_oeis_a067182_R1_H1_R1_H2_R1
