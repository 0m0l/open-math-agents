import Mathlib

/-!
# Is uniform distribution on unit sphere subgaussian?

Source: https://mathoverflow.net/questions/263922
Credit: @yhay81

Let `X` be uniformly distributed on the unit sphere `S^{d-1}` of `ℝ^d`. The question asks whether
`X` is sub-Gaussian (and then for its Orlicz `ψ₂` norm). A comment answers yes: `X` is bounded,
since `‖X‖ = 1` surely.

Stated here: for `d ≥ 1`, with the uniform probability measure on the unit sphere of
`EuclideanSpace ℝ (Fin d)` (the surface measure `volume.toSphere` normalized to total mass one),
every one-dimensional marginal `⟪X, u⟫` along a unit vector `u`, once centered, has a
sub-Gaussian moment generating function with variance proxy `1`:
`E[exp(t (⟪X, u⟫ - E⟪X, u⟫))] ≤ exp(t² / 2)` for all real `t`.

Not stated here: the exact value of the `ψ₂` norm asked for in the second sentence.
-/

namespace OMA.S_mo_263922

open MeasureTheory ProbabilityTheory

/-- Every centered one-dimensional marginal of the uniform distribution on the unit sphere of
`ℝ^d` is sub-Gaussian with variance proxy `1`. -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      HasSubgaussianMGF
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          inner ℝ (x : EuclideanSpace ℝ (Fin d)) u -
            ∫ y, inner ℝ (y : EuclideanSpace ℝ (Fin d)) u
              ∂(ProbabilityTheory.cond (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
                Set.univ))
        1 (ProbabilityTheory.cond (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
          Set.univ) := by
  sorry

end OMA.S_mo_263922
