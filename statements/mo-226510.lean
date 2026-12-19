import Mathlib

/-! # Estimate for the first eigenvalue of the Laplacian
https://mathoverflow.net/questions/226510

The parameter is the closed oriented circle ℝ/(2πℤ), represented by periodic
coordinates. The constant squared speed g > 0 gives an immersion with induced
metric g dt². The equation F'' + g F = 0 says it is geodesic in the unit sphere
(minimal). A positive eigenvalue of -u''/g below 1 rules out first eigenvalue 1.
-/
namespace OMA.S_mo_226510

theorem main : ∃ (F : Fin 3 → ℝ → ℝ) (g : ℝ) (u : ℝ → ℝ) (ev : ℝ),
    0 < g ∧
    (∀ i, Function.Periodic (F i) (2 * Real.pi) ∧ ContDiff ℝ ⊤ (F i)) ∧
    (∀ t, ∑ i, (F i t)^2 = 1) ∧
    (∀ t, ∑ i, (deriv (F i) t)^2 = g) ∧
    (∀ i t, deriv (deriv (F i)) t + g * F i t = 0) ∧
    Function.Periodic u (2 * Real.pi) ∧ ContDiff ℝ ⊤ u ∧
    (∃ t, u t ≠ 0) ∧ 0 < ev ∧ ev < 1 ∧
    (∀ t, -(deriv (deriv u) t) / g = ev * u t) := by sorry

end OMA.S_mo_226510
