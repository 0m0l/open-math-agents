import Mathlib
/-! # Algebraicity of plane curves in terms of curvature
https://mathoverflow.net/questions/269150
-/
namespace OMA.S_mo_269150
/-- A global graph criterion: in affine graph coordinates it suffices that the
second derivative (the transverse acceleration) be bounded. -/
theorem main : ∀ (C : Set (ℂ × ℂ)) (f : ℂ → ℂ), Differentiable ℂ f →
    C = {p | p.2 = f p.1} → (∃ M : ℝ, ∀ z, ‖deriv (deriv f) z‖ ≤ M) →
    ∃ a b c : ℂ, C = {p | p.2 = a * p.1 ^ 2 + b * p.1 + c} := by sorry
end OMA.S_mo_269150
