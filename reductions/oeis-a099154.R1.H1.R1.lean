import OMAReductions.R_oeis_a099154_R1
import Mathlib

/-!
# Step `oeis-a099154.R1.H1.R1`: split off the boundary index `k = 123`

`H1` of that reduction asserts that every square interval above the 122nd contains a twin prime pair:

    ∀ k : ℕ, 122 < k → 1 ≤ twinPrimesInSquareInterval k

The hypothesis `122 < k` makes `k = 123` the smallest admissible index, so the split is by `k = 123` versus `123 < k`:

* `H1` — `k = 123`: a **single concrete instance** — that the interval between `123²` and `124²` contains at least one twin
  prime pair. Every quantity is a specific number, so the claim is one finite verification with no uniformity in `k`.
* `H2` — `123 < k`: the general range, where the count must stay positive for every admissible `k` — the substantive claim,
  and the one in which the distribution of twin primes across square intervals matters.

`k = 123` is the boundary of the admissible set, the one index a uniform-in-`k` argument need not cover. The conclusion is
the single inequality `1 ≤ …` with no existential, so the glue is a plain `by_cases`.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a099154_R1`; its `open OMA.S_oeis_a099154` is
repeated below (round 621 — `twinPrimesInSquareInterval` is used unqualified); both branches nonempty (`k = 123` and
`k = 124`) (round 506/620); decidable axis, no witness (round 509); no existential constant (round 582/594); no `let`
(round 486); neither branch is an identity (round 638).

**Verbatim copy** of `122 < k → 1 ≤ twinPrimesInSquareInterval k` (rounds 668–669); free-target check with content
deduplication (round 681).

Note this statement has **no restrictive hypothesis** — only a numeric bound — so the axis is the boundary peel rather than
the legible-set split of rounds 684–687. That is the appropriate choice for a statement whose only hypothesis is a
threshold: there is no set to read off, so the range boundary is the sole available cut. Recorded to keep clear which kind
of split each round uses, since they now occur side by side.
-/

-- Reduction oeis-a099154.R1.H1.R1 of step oeis-a099154.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a099154_R1_H1_R1

open OMA.S_oeis_a099154

/-- The boundary index `k = 123`. -/
def H1 : Prop :=
  ∀ k : ℕ, 122 < k → k = 123 → 1 ≤ twinPrimesInSquareInterval k

/-- The general range `123 < k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 122 < k → k ≠ 123 → 1 ≤ twinPrimesInSquareInterval k

theorem main : H1 → H2 → OMA.R_oeis_a099154_R1.H1 := by
  intro h1 h2 k hk
  by_cases h : k = 123
  · exact h1 k hk h
  · exact h2 k hk h

end OMA.R_oeis_a099154_R1_H1_R1
