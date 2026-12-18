import Mathlib

/-!
# Is the complement of a three-dimensional Brownian path deterministic up to homeomorphism?

Source: https://mathoverflow.net/questions/500979

The main question asks whether the complement of the entire forward Brownian
path in three dimensions almost surely has a fixed homeomorphism type. The
fixed manifold is represented by an open subset of Euclidean three-space.
This formulation uses that the range of continuous three-dimensional Brownian
motion is almost surely closed by transience. The coordinates are independent
standard real Brownian motions.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_500979

open MeasureTheory ProbabilityTheory

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem main : ∃ U : Set Space, IsOpen U ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : NNReal → Ω → Space),
      (∀ i : Fin 3, IsBrownianReal (fun t ω ↦ B t ω i) P) →
      iIndepFun (fun (i : Fin 3) ω (t : NNReal) ↦ B t ω i) P →
      ∀ᵐ ω ∂P, Nonempty (↥U ≃ₜ {x : Space // x ∉ Set.range (fun t ↦ B t ω)}) := by
  sorry

end OMA.S_mo_500979
