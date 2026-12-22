import Mathlib

/-! # Regularity of the distance from the boundary in singular Riemannian manifolds
https://mathoverflow.net/questions/228935

On the smooth half-plane use the metric `(1 + sqrt x)^2 dx^2 + x^2 dy^2`.
The radial coordinate vector has unit boundary norm. -/
namespace OMA.S_mo_228935
open Set
noncomputable def speed (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (((1 + Real.sqrt (x t)) * deriv x t)^2 + (x t * deriv y t)^2)
noncomputable def D (a b : ℝ) : ℝ := sInf {L | ∃ x y : ℝ → ℝ, ContDiff ℝ 1 x ∧ ContDiff ℝ 1 y ∧ x 0 = 0 ∧ x 1 = a ∧ y 1 = b ∧ (∀ t ∈ Icc 0 1, 0 ≤ x t) ∧ L = ∫ t in (0:ℝ)..1, speed x y t}
theorem main : (∀ a b, 0 ≤ a → D a b = a + (2/3:ℝ) * a ^ (3/2:ℝ)) ∧
  ∀ r : ℝ, 0 < r → ¬ ContDiffOn ℝ 2 (fun a => D a 0) (Icc 0 r) := by sorry
end OMA.S_mo_228935
