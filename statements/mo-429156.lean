import Mathlib
/-! # Explicit constants for elliptic a priori estimates
https://mathoverflow.net/questions/429156

Fourier realization of complex one-forms on the circle of length 2π, in the unit frame dt and with normalized measure. The Hodge Laplacian has multiplier n². We use the Bessel-potential Sobolev norm, p=2, l=0. Orthogonality to harmonic forms is vanishing of the constant coefficient.
-/
namespace OMA.S_mo_429156
noncomputable section
def lap (u : ℤ → ℂ) (n : ℤ) : ℂ := ((n : ℂ)^2) * u n
def energy (u : ℤ → ℂ) (n : ℤ) : ℝ := ((1 + (n : ℝ)^2) * ‖u n‖)^2
def L2 (u : ℤ → ℂ) : ℝ := Real.sqrt (∑' n, ‖u n‖^2)
def H2 (u : ℤ → ℂ) : ℝ := Real.sqrt (∑' n, energy u n)
theorem main : ∀ u : ℤ → ℂ, Summable (energy u) →
  H2 u ≤ 2 * (L2 (lap u) + L2 u) ∧ (u 0 = 0 → H2 u ≤ 2 * L2 (lap u)) := by sorry
end
end OMA.S_mo_429156
