import OMAReductions.R_oeis_a337015_R1
import Mathlib

/-!
# Step `oeis-a337015.R1.H1.R1`: split off the even prime `n = 2`

`H1` of that reduction is a logarithmic lower bound at prime indices:

    ∀ n : ℕ, n.Prime → ((n : ℝ) - 1) / 2 < Real.log ((A005432 n : ℝ) / (a n : ℝ))

The split is by `n = 2` versus `n ≠ 2`, and `2` is genuinely distinguished:

* `H1` — `n = 2`: the **unique even prime**. The left-hand side is `(2 - 1) / 2 = 1/2`, so the claim is
  `1/2 < log (A005432 2 / a 2)` — a bound at a single index, where both sequence values are concrete and the inequality is a
  numerical comparison. It is also the one case in which `n - 1` is odd, so any argument exploiting the parity of `n - 1`
  does not apply uniformly.
* `H2` — `n ≠ 2`, so `n` is an odd prime: the general case, where `(n - 1)/2` grows with `n` and the logarithmic growth of
  the ratio `A005432 n / a n` must dominate it. This is the substantive range, and the one in which the parity
  `n - 1` even is available throughout.

The split separates the single even prime — where the bound is a concrete numerical fact and `n - 1` has the wrong parity
for the general argument — from the odd primes, where the bound is asymptotic.

Both branches are nonempty (`n = 2` and `n = 3`), so there is no empty branch; neither is an identity (round 638) — even at
`n = 2` the claim is a numerical inequality rather than a restatement.

**Rules checked before writing:** parent declares `namespace OMA.R_oeis_a337015_R1`; its `open OMA.S_oeis_a337015` is
repeated below (round 621 — `a` and `A005432` are used unqualified); both branches nonempty (round 506/620); decidable axis,
no witness (round 509); no existential constant (round 582/594); no `let` (round 486).

**Free-target check (round 671's method):** absent from `upstream/main` and from the file list of all open PRs.

Selected with round 673's multi-parameter filter (three bound variables in the scan's count).
-/

-- Reduction oeis-a337015.R1.H1.R1 of step oeis-a337015.R1.H1
-- Credit: @thread3d

namespace OMA.R_oeis_a337015_R1_H1_R1

open OMA.S_oeis_a337015

/-- The even prime `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n.Prime → n = 2 → ((n : ℝ) - 1) / 2 < Real.log ((A005432 n : ℝ) / (a n : ℝ))

/-- The odd primes `n ≠ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n.Prime → n ≠ 2 → ((n : ℝ) - 1) / 2 < Real.log ((A005432 n : ℝ) / (a n : ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a337015_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 2
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a337015_R1_H1_R1
