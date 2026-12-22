import Mathlib

/-!
# Homotopy classes of maps between open annuli (Teichmuller's theorem for annuli)
Source: https://mathoverflow.net/questions/56485
Question 1 asks whether one need not fix a homotopy class of maps between the open annuli
`A(1,r1)` and `A(1,r2)` because all maps between two annuli are homotopic. Claim below: this is
false. For all `r1, r2 > 1` there are two homeomorphisms `f, g` from the open annulus
`{z : 1 < |z| < r1}` onto `{z : 1 < |z| < r2}` that are not homotopic as continuous maps
(one preserves and one reverses the orientation of the core circle, so they have degrees 1 and -1).
-/

namespace OMA.S_mo_56485

/-- The open annulus `{z : ℂ | 1 < |z| < r}`. -/
def Ann (r : ℝ) : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < r}

theorem main : ∀ r₁ r₂ : ℝ, 1 < r₁ → 1 < r₂ →
    ∃ f g : Ann r₁ ≃ₜ Ann r₂,
      ¬ ContinuousMap.Homotopic (f : C(Ann r₁, Ann r₂)) (g : C(Ann r₁, Ann r₂)) := by
  sorry

end OMA.S_mo_56485
