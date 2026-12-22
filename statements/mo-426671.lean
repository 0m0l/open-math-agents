import Mathlib

/-!
# Boundary regularity under the uniform exterior sphere condition

Source: https://mathoverflow.net/questions/426671

This answers the original first question for the uniform exterior sphere
condition alone. Even continuity of the conformal map on the closure can fail,
so no positive Hölder exponent is guaranteed. The separate question with a
Lipschitz boundary is outside this scope.
-/

namespace OMA.S_mo_426671

/-- An open disk of one fixed positive radius lies outside the domain and is
incident to each boundary point. -/
def UniformExteriorSphere (Ω : Set ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ q ∈ frontier Ω,
    ∃ c : ℂ, Metric.ball c r ⊆ Ωᶜ ∧ dist q c = r

/-- A holomorphic bijection of plane domains is a conformal equivalence. -/
def ConformalMapOntoDisk (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ Set.BijOn f Ω (Metric.ball 0 1)

theorem main :
    ∃ (Ω : Set ℂ) (f : ℂ → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ UniformExteriorSphere Ω ∧
      ConformalMapOntoDisk Ω f ∧
      ¬ ∃ F : ℂ → ℂ, ContinuousOn F (closure Ω) ∧ Set.EqOn F f Ω := by
  sorry

end OMA.S_mo_426671
