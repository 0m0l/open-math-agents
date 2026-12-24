import Mathlib

/-!
# Convergence of the first-order correction in the prophet secretary problem

Source: https://arxiv.org/abs/2612.28096
Credit: @Ico-NLE

Dongchen Li, *Sharp 1/n Convergence Rates in Prophet Inequalities*, §7, item 2.
This is the existence question for random order with visible identities.
We use (1) and (4) and the Bellman recursion (43)–(45) with all extra rewards
`cᵢ = 0`, which is the ordinary stopping problem of §1.1.
-/

namespace OMA.S_finance_prophet_secretary_finite_size_limit

open Filter MeasureTheory
open scoped NNReal Topology

/-- The known laws of the labelled items may all be different. -/
abbrev Laws (n : ℕ) := Fin n → ProbabilityMeasure ℝ≥0

variable {n : ℕ}

/-- Independence gives the product law of the vector of values in label order. -/
noncomputable def jointLaw (μ : Laws n) : Measure (Fin n → ℝ≥0) :=
  (ProbabilityMeasure.pi μ).toMeasure

noncomputable def maxValue (x : Fin n → ℝ≥0) : ℝ :=
  (Finset.univ.sup x : ℝ≥0)

/-- The prophet sees all values. -/
noncomputable def prophet (μ : Laws n) : ℝ :=
  ∫ x, maxValue x ∂(jointLaw μ)

/-- The positive finite expectation condition in (1). Since each coordinate
is bounded by the maximum, every marginal has finite first moment as well. -/
def Admissible (μ : Laws n) : Prop :=
  Integrable maxValue (jointLaw μ) ∧ 0 < prophet μ

/-- Given the observed history, the next label `i` is uniform on the remaining
set `s`. Its value has law `μ i`. The unobserved values retain their product
law and their order is still uniform. Thus, after seeing `i` and `x`, the best
continuation value is `v (s.erase i)`. Any randomized decision is bounded in
expectation by the larger of this value and `x`, attained by taking `x` when
it meets or exceeds the continuation value. -/
noncomputable def bellman (μ : Laws n) (v : Finset (Fin n) → ℝ)
    (s : Finset (Fin n)) : ℝ :=
  if s.Nonempty then
    (∑ i ∈ s, ∫ x : ℝ≥0, max (x : ℝ) (v (s.erase i)) ∂(μ i).toMeasure) / s.card
  else 0

/-- Each rejection removes one label. Starting at the full set, exactly `n`
steps of backward induction suffice, with payoff zero for taking nothing. -/
noncomputable def online (μ : Laws n) : ℝ :=
  (bellman μ)^[n] (fun _ => 0) Finset.univ

/-- Equation (1) for random order, over all admissible tuples of laws. -/
noncomputable def worstRatio (n : ℕ+) : ℝ :=
  sInf {r : ℝ | ∃ μ : Laws n.val, Admissible μ ∧ r = online μ / prophet μ}

/-- By (4), padding with a zero item makes the ratios nonincreasing, so their
infimum over positive sizes is their limit. -/
noncomputable def limitingRatio : ℝ :=
  sInf (Set.range worstRatio)

/-- Does the scaled gap converge to a finite limit? -/
theorem main :
    ∃ L : ℝ, Tendsto (fun n : ℕ+ => (n.val : ℝ) * (worstRatio n - limitingRatio))
      atTop (𝓝 L) := by
  sorry

end OMA.S_finance_prophet_secretary_finite_size_limit
