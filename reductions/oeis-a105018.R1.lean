import OMAStatements.S_oeis_a105018

-- Reduction oeis-a105018.R1 of A105018: Indices of the irregular primes.
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A105018: Siegel's density split into its two one-sided halves

`main` claims `count N / N -> 1 - exp (-(1/2))`, where `count N` is the number of irregular primes
among the first `N` primes. The prediction is Siegel's heuristic (1964): a prime `p` is irregular
with probability about `1 - exp (-(1/2))`, because each even `k` with `2 <= k <= p - 3` contributes
an independent chance `1/p` that `p` divides the numerator of `B_k`, and the number of such `k` is
about `p/2`.

All the substance of the conjecture sits in the two one-sided estimates below. They are
independent: a lower bound for the proportion says nothing about an upper bound, and each needs its
own half of the heuristic (a lower-bound count and an upper-bound count of regular primes). Once
both hold the limit is an epsilon squeeze, which is what `main` does. Nothing else is used: the two
halves already carry the whole content, so the squeeze is pure real analysis.

The constant is not used below except as an abbreviation, so a mistake in its value could not
make `main` easier: `H1` and `H2` pin the same number the target does.
-/

namespace OMA.R_oeis_a105018_R1

open OMA.S_oeis_a105018
open Filter Topology

/-- Lower half of the density: eventually at least `(1 - exp (-(1/2))) - ε` of the first `N` primes
are irregular. This is the direction that needs a lower bound for the count of irregular primes. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (1 - Real.exp (-(1 / 2))) - ε ≤ (count N : ℝ) / N

/-- Upper half of the density: eventually at most `(1 - exp (-(1/2))) + ε` of the first `N` primes
are irregular. This is the direction that needs an upper bound for the count of irregular primes,
equivalently a lower bound for the regular ones. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (count N : ℝ) / N ≤ (1 - Real.exp (-(1 / 2))) + ε

/-- Two one-sided density bounds give the limit: the epsilon squeeze. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a105018.main := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (h1 (ε / 2) hε2)
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (h2 (ε / 2) hε2)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have hl : (1 - Real.exp (-(1 / 2))) - ε / 2 ≤ (count N : ℝ) / N :=
    hN1 N (le_trans (le_max_left _ _) hN)
  have hu : (count N : ℝ) / N ≤ (1 - Real.exp (-(1 / 2))) + ε / 2 :=
    hN2 N (le_trans (le_max_right _ _) hN)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_oeis_a105018_R1
