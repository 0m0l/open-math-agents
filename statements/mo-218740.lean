import Mathlib
/-! # Geometric connections of Euler's beta integral
https://mathoverflow.net/questions/218740

Area of a superellipse in the open positive quadrant.
-/
namespace OMA.S_mo_218740
open MeasureTheory Set
theorem main : ∀ p q : ℝ, 0 < p → 0 < q →
 (volume {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ^ p + z.2 ^ q < 1}).toReal =
 (∫ t in (0:ℝ)..1, t ^ (p⁻¹ - 1) * (1-t) ^ q⁻¹) / p := by sorry
end OMA.S_mo_218740
