import Mathlib

/-!
# Dimension dependence of the Dirichlet Schauder estimate on balls

Source: https://mathoverflow.net/questions/396616 (CC BY-SA 4.0)
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We formulate the question about improving exponential dimension dependence
for the Laplacian on Euclidean unit balls with zero Dirichlet data. For
each Hölder exponent and each base strictly above one, a single prefactor
should give an estimate in every dimension with that exponential base.
The derivative norms are Euclidean operator norms.
-/

namespace OMA.S_mo_396616

open Laplacian

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The supremum norm on a set. -/
noncomputable def supNorm {E F : Type} [Norm F] (s : Set E) (f : E → F) : ℝ :=
  ⨆ x : s, ‖f x‖

/-- The α-Hölder seminorm relative to the given set. -/
noncomputable def holderSeminorm {E F : Type} [MetricSpace E] [NormedAddCommGroup F]
    (α : ℝ) (s : Set E) (f : E → F) : ℝ :=
  sSup ({0} ∪ {r | ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
    r = ‖f x - f y‖ / Real.rpow (dist x y) α})

/-- The global C^(2,α) norm on the ball, using derivatives up to second order. -/
noncomputable def schauderNorm {d : ℕ} (α : ℝ) (s : Set (Space d)) (u : Space d → ℝ) : ℝ :=
  supNorm s u + supNorm s (fderiv ℝ u) +
    supNorm s (iteratedFDeriv ℝ 2 u) + holderSeminorm α s (iteratedFDeriv ℝ 2 u)

/-- The homogeneous Dirichlet estimate for the Laplacian has subexponential dimension dependence. -/
theorem main :
    ∀ (α b : ℝ), 0 < α → α < 1 → 1 < b →
      ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d →
        ∀ (u f : Space d → ℝ),
          ContDiff ℝ ⊤ u → ContDiff ℝ ⊤ f →
          (∀ x ∈ Metric.sphere (0 : Space d) 1, u x = 0) →
          (∀ x ∈ Metric.ball (0 : Space d) 1, Δ u x = f x) →
          let B := Metric.closedBall (0 : Space d) 1
          schauderNorm α B u ≤ C * b ^ d * (supNorm B f + holderSeminorm α B f) := by
  sorry

end OMA.S_mo_396616
