import Mathlib

namespace OMA.S_mo_415335

/-- Completeness of the Lebesgue space $L^p(X, \mathcal{F}, \mu)$ for $1 \le p \le \infty$
(Riesz–Fischer theorem, MathOverflow 415335). -/
theorem main :
    ∀ (α : Type*) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (p : ENNReal) [Fact (1 ≤ p)],
      CompleteSpace (MeasureTheory.Lp ℝ p μ) := by
  sorry

end OMA.S_mo_415335
