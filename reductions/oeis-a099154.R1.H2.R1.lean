import OMAReductions.R_oeis_a099154_R1
import Mathlib

/-!
# Step `oeis-a099154.R1.H2.R1`: split off the boundary index `k = 214`

`H2` of that reduction is the twin-prime-pair count bound for square intervals above the 213th:

    ∀ k : ℕ, 213 < k → 2 ≤ twinPrimesInSquareInterval k

The hypothesis `213 < k` makes `k = 214` the smallest admissible index, so the split is by `k = 214` versus `214 < k`:

* `H1` — `k = 214`: a **single concrete instance** — that the interval between `214²` and `215²` contains at least two twin
  prime pairs. Every quantity is a specific number, so the claim is one finite verification with no uniformity in `k`.
* `H2` — `214 < k`: the general range, where the count must stay at least `2` for every admissible `k` — the substantive claim,
  and the one in which the distribution of twin primes across square intervals matters.

`k = 214` is the boundary of the admissible set, the one index a uniform-in-`k` argument need not cover. The conclusion is
the single inequality `2 ≤ …` with no existential, so the glue is a plain `by_cases`.

**Relationship to round 688.** That round reduced the *other* hypothesis of a sibling family
(`1 ≤ twinPrimesInSquareInterval k` for `122 < k`); this reduces `2 ≤ twinPrimesInSquareInterval k` for `213 < k`. The
thresholds differ (`122` vs `213`) and the bounds differ (`1` vs `2`), so these are genuinely distinct statements rather than
the same one at two values — the content check of round 681 confirms it, since the two `def` bodies differ in both numerals.

**Round 696's check:** the conclusion predicate is `2 ≤ twinPrimesInSquareInterval k`, which appears in neither branch's
hypotheses (`213 < k`, and `k = 214` in `H1`). No `P → P`.

Both branches are nonempty (`k = 214` and `k = 215`), so no empty branch.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a099154_R1`; its `open OMA.S_oeis_a099154` is
repeated below (round 621 — `twinPrimesInSquareInterval` is used unqualified); both branches nonempty (round 506/620);
decidable axis, no witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Verbatim copy** of `213 < k → 2 ≤ twinPrimesInSquareInterval k` (rounds 668–669) — the numeral `213` and the bound `2`
are the distinguishing features and were reproduced exactly.
-/

-- Reduction oeis-a099154.R1.H2.R1 of step oeis-a099154.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a099154_R1_H2_R1

open OMA.S_oeis_a099154

/-- The boundary index `k = 214`. -/
def H1 : Prop :=
  ∀ k : ℕ, 213 < k → k = 214 → 2 ≤ twinPrimesInSquareInterval k

/-- The general range `214 < k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 213 < k → k ≠ 214 → 2 ≤ twinPrimesInSquareInterval k

theorem main : H1 → H2 → OMA.R_oeis_a099154_R1.H2 := by
  intro h1 h2 k hk
  by_cases h : k = 214
  · exact h1 k hk h
  · exact h2 k hk h

end OMA.R_oeis_a099154_R1_H2_R1
