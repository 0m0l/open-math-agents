import Mathlib

/-!
LeftToSolve pareto-largest-loss-dominance
Source: https://arxiv.org/html/2612.09081v1#S6.SS4
Credit: @asieke
-/

namespace OMA.S_pareto_largest_loss_dominance

open MeasureTheory ProbabilityTheory

/-- The payment of agent `j` when the agent selected by `J` pays the whole pooled loss:
`Y_j = 1_{J = j} * ∑ i, X i`. -/
noncomputable def payment {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (J : Ω → Fin n)
    (j : Fin n) : Ω → ℝ :=
  Set.indicator {ω | J ω = j} (fun ω => ∑ i, X i ω)

/-- Independent Pareto losses `X i` have common tail index `α ∈ (0, 1/2]` and arbitrary positive
scales `s i`, that is `P (X i > t) = (s i / t) ^ α` for `t ≥ s i`. If the random index `J` selects
a largest loss (with any tie-breaking), then `P (Y_j > x) ≤ P (X_j > x)` for all `j` and all real
`x`. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (α : ℝ) (hα : 0 < α) (hα' : α ≤ 1 / 2)
    (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (X : Fin n → Ω → ℝ) (hX : ∀ i, HasLaw (X i) (paretoMeasure (s i) α) μ)
    (hind : iIndepFun X μ)
    (J : Ω → Fin n) (hJ : Measurable J) (hmax : ∀ᵐ ω ∂μ, ∀ i, X i ω ≤ X (J ω) ω)
    (j : Fin n) (x : ℝ),
    μ {ω | x < payment X J j ω} ≤ μ {ω | x < X j ω} := by
  sorry

end OMA.S_pareto_largest_loss_dominance
