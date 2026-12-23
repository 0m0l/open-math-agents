import Mathlib

open scoped ContDiff

/-!
# Diffeomorphic extension of a sphere homeomorphism

MathOverflow question 70103 asks whether every homeomorphism of the unit
two-sphere extends to a diffeomorphism of the closed unit three-ball.
https://mathoverflow.net/questions/70103

The sphere and ball are given by their Euclidean coordinate equations.
Smoothness of the two inverse maps is taken up to the boundary.
-/

namespace OMA.S_mo_70103

abbrev Space := ℝ × (ℝ × ℝ)

def squaredLength (p : Space) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

def sphere : Set Space := {p | squaredLength p = 1}

def ball : Set Space := {p | squaredLength p ≤ 1}

theorem main : ∀ h : sphere ≃ₜ sphere, ∃ F G : Space → Space,
    ContDiffOn ℝ ∞ F ball ∧ ContDiffOn ℝ ∞ G ball ∧
    Set.MapsTo F ball ball ∧ Set.MapsTo G ball ball ∧
    Set.LeftInvOn G F ball ∧ Set.RightInvOn G F ball ∧
    (∀ p : sphere, F p.1 = (h p).1) := by
  sorry

end OMA.S_mo_70103
