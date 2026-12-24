import OMAReductions.R_oeis_a262731_R1
import Mathlib

/-!
# Step `oeis-a262731.R1.H2.R1`: split off the least admissible `n = 2`

`H2` of that reduction asserts infinitude of a set for all `n ≥ 2`:

    ∀ n : ℕ, 2 ≤ n → (S n).Infinite

The hypothesis `2 ≤ n` is a legible **non-strict** lower bound, so its least element is **`2`** — the bound itself, with no adjustment. The split is by `n = 2` versus
`n ≠ 2`.

**Sixth predictive application of round 904's rule**, and the case that exercises the *non-strict* half of it: `c ≤ n` ⇒ least element `c`, whereas `c < n` would give
`c + 1`. Second instance of the non-strict row with a bound above `1` (after `256 ≤ r` at round 867).

| lower bound form | least admissible | rounds |
|---|---|---|
| `c ≤ n` (non-strict) | `c` | 846, 867, 894, 901, 902, 905, **910** |
| `c < n` (strict) | `c + 1` | 880, 895, 896, 897, 898, 903, 904, 906, 907, 908, 909 |
| no lower bound | `0` | 812, 857, 862, 864 |
| no upper bound (lower only) | the bound | 830, 863, 865 |

**Second instance of the `Set.Infinite` conclusion** (after `oeis-a234346` at round 900). That form has no connective head, so no structural split is available (round 889's
taxonomy) — but it *is* splittable on the parameter, which is what round 900 established when it found that my long-standing `Infinite` token exclusion was over-broad.

**A single-bound case**: only `2 ≤ n` restricts `n`, with no upper bound. So the admissible set is the half-line `[2, ∞)` and both branches are infinite. That distinguishes
it from the eighteen two-sided cases where at least one branch was finite.

**The parent declares `open OMA.S_oeis_a262731`** and no other opens; repeated below (round 621 — `S` unqualified).

**Occupancy verified per path**; absent. Ninth family from the refreshes, and a new one (`oeis-a262731` — note the `oeis-` prefix, not `OeisA`).

Both branches are nonempty (`n = 2` and `n = 3`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a262731_R1` with the single open; namespace convention verified by the check (round 856). No `let`, no
`∀ᶠ`; verbatim copy of `2 ≤ n → (S n).Infinite`.
-/

-- Reduction oeis-a262731.R1.H2.R1 of step oeis-a262731.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a262731_R1_H2_R1

open OMA.S_oeis_a262731

/-- The least admissible `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n = 2 → (S n).Infinite

/-- The remaining range `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≠ 2 → (S n).Infinite

theorem main : H1 → H2 → OMA.R_oeis_a262731_R1.H2 := by
  intro h1 h2 n h2n
  by_cases h : n = 2
  · exact h1 n h2n h
  · exact h2 n h2n h

end OMA.R_oeis_a262731_R1_H2_R1
