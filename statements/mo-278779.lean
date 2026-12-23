import Mathlib

/-!
# Roberts orthogonality and α-Isosceles orthogonality

Source: https://mathoverflow.net/questions/278779
Credit: @marcusbuffett
-/

namespace OMA.S_mo_278779

open scoped BigOperators

/-- Roberts orthogonality tests every real multiple of the second vector.
For each fixed nonzero scale, the corresponding isosceles test is strictly weaker. -/
theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) (a : ℝ),
      (∀ t : ℝ, ‖x - t • y‖ = ‖x + t • y‖) →
      ‖x - a • y‖ = ‖x + a • y‖) ∧
    (∀ a : ℝ, a ≠ 0 → ∃ x y : ℝ × ℝ,
      ‖x - a • y‖ = ‖x + a • y‖ ∧
      ¬ (∀ t : ℝ, ‖x - t • y‖ = ‖x + t • y‖)) := by sorry

end OMA.S_mo_278779
