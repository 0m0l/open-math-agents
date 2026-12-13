import Mathlib

/-!
# Rademacher's theorem

The question asks about topologies on spaces of Lipschitz maps between compact metric spaces and
whether Rademacher's theorem (Lipschitz functions are differentiable almost everywhere) carries over
to maps between Riemannian manifolds. Formalized here: Rademacher's theorem in Euclidean space: a
Lipschitz map `ℝⁿ → ℝᵐ` is differentiable at almost every point.

Source: https://mathoverflow.net/questions/496234
-/

namespace OMA.S_mo_496234

theorem main : ∀ (n m : ℕ) (C : NNReal) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
    LipschitzWith C f →
    ∀ᶠ x in MeasureTheory.ae (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))),
      DifferentiableAt ℝ f x := by
  sorry

end OMA.S_mo_496234
