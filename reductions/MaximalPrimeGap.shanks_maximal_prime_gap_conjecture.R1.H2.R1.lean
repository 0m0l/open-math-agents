import OMAReductions.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1
import Mathlib

/-!
# Step `MaximalPrimeGap…R1.H2.R1`: split the lower-bound slack at `ε = 1/2`

`H2` of that reduction is the **lower** half of Shanks' maximal prime gap conjecture, the companion to round 654's upper
half:

    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, (1 - ε) * (log x) ^ 2 ≤ (sup_primeGap x : ℝ)

The split is by `1 / 2 ≤ ε` versus `ε < 1 / 2`:

* `H1` — `1 / 2 ≤ ε`: the coefficient `1 - ε` is at most `1 / 2`, so the claim is that the maximal gap eventually
  exceeds **half** of `(log x)²`. This is the **loose** form, and it is the regime where the statement has real content:
  for `ε ≥ 1` the coefficient is `≤ 0` and the bound is implied by nonnegativity of gaps, so everything of interest sits
  in `1/2 ≤ ε < 1`.
* `H2` — `0 < ε < 1 / 2`: the coefficient exceeds `1 / 2`, up to nearly `1`, giving the **tight** form — that the gap
  eventually exceeds almost all of `(log x)²`. This is the strong direction of Shanks' conjecture.

The threshold `1/2` is chosen so that neither branch degenerates: below it the coefficient is genuinely above `1/2`, above
it the coefficient is at most `1/2` but still nonnegative for `ε < 1` (the sub-regime `ε ≥ 1` being the trivially-implied
part, which stays inside `H1` rather than forming a branch of its own — avoiding an uninformative split at `ε = 1`).

Both branches are nonempty (`ε = 1/2` and `ε = 1/4`), so no empty branch; the axis is decidable and involves no
existential witness.

**Rules checked before writing:** parent declares `namespace OMA.R_MaximalPrimeGap_…_R1`; no `open` line needed for the
names used; both branches inhabited (round 506/620); no existential constant (round 582/594); no `let` (round 486);
neither branch is an identity (round 638 — the degenerate `ε ≥ 1` sub-regime is folded into `H1` rather than split out).

Companion to round 654: together the two reductions decompose the two-sided asymptotic from below and above.
-/

-- Reduction MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.R1.H2.R1 of step
-- MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.R1.H2
-- Credit: @thread3d

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1

/-- The loose regime `1/2 ≤ ε`, containing the trivially-implied `ε ≥ 1` part. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → 1 / 2 ≤ ε →
    ∀ᶠ x : ℝ in Filter.atTop, (1 - ε) * (Real.log x) ^ 2 ≤ (sup_primeGap x : ℝ)

/-- The tight regime `0 < ε < 1/2`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∀ᶠ x : ℝ in Filter.atTop, (1 - ε) * (Real.log x) ^ 2 ≤ (sup_primeGap x : ℝ)

theorem main : H1 → H2 →
    OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1.H2 := by
  intro h1 h2 ε hε
  by_cases h : 1 / 2 ≤ ε
  · exact h1 ε hε h
  · exact h2 ε hε (by linarith)

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1
