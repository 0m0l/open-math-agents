import Mathlib

/-!
# Differentiability of the Jacobian-weighted slice density of a box

Source: https://mathoverflow.net/questions/286824
Credit: @marcusbuffett

Use the integer homogeneous form F(x₁,x₂) = x₁ + x₂ and the box [0,1]².
The coordinates (F,x₂) have Jacobian determinant 1 everywhere. At
parameter μ the density is the length of the allowed interval of x₂.
-/

namespace OMA.S_mo_286824

open MeasureTheory

noncomputable def sliceDensity (μ : ℝ) : ℝ :=
  volume.real {y : ℝ | y ∈ Set.Icc 0 1 ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, x + y = μ}

theorem main :
    (∀ x y : ℝ, deriv (fun x => x + y) x = 1) ∧
    ¬ DifferentiableAt ℝ sliceDensity 1 := by sorry

end OMA.S_mo_286824
