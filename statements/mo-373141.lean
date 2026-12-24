import Mathlib

namespace OMA.S_mo_373141

open MeasureTheory

/-- Well-definedness of integration on a quotient space `Γ \ X` (such as `Γ \ ℍ` for a discrete
subgroup `Γ ≤ SL(2, ℝ)` acting on the upper half-plane `ℍ` with hyperbolic measure):
for a countable group `Γ` acting by measurable, measure-preserving maps on a measure space `(X, μ)`,
the integral of any `Γ`-invariant measurable function `f : X → ENNReal` over a measurable
fundamental domain `s` is independent of the choice of fundamental domain. -/
theorem main :
    ∀ (Γ : Type) [Group Γ] [Countable Γ]
      (X : Type) [MeasurableSpace X] [MulAction Γ X] [MeasurableConstSMul Γ X]
      (μ : Measure X) [SMulInvariantMeasure Γ X μ]
      (s t : Set X),
      IsFundamentalDomain Γ s μ →
      IsFundamentalDomain Γ t μ →
      ∀ (f : X → ENNReal), Measurable f →
      (∀ (g : Γ) (x : X), f (g • x) = f x) →
      ∫⁻ x in s, f x ∂μ = ∫⁻ x in t, f x ∂μ := by
  sorry

end OMA.S_mo_373141
