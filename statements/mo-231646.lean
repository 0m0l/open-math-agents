import Mathlib

/-! # Non-self adjoint Sturm-Liouville problem
https://mathoverflow.net/questions/231646

Every Neumann eigenvalue lies in the open lower half-plane. -/
namespace OMA.S_mo_231646
noncomputable def V (α β m x : ℝ) : ℂ :=
  ((m*(m+1) : ℝ) : ℂ) / ((x^2 : ℝ) * (1 + Complex.I * ((α * Real.exp (β*x) : ℝ) : ℂ)))
theorem main : ∀ (a b α β m : ℝ), 0 < a → a < b → 0 < α → 0 < β → 0 < m →
  ∀ (eig : ℂ) (y v w : ℝ → ℂ),
  (∀ x ∈ Set.Icc a b, HasDerivAt y (v x) x) →
  (∀ x ∈ Set.Icc a b, HasDerivAt v (w x) x) → v a = 0 → v b = 0 →
  (∀ x ∈ Set.Ioo a b, -w x + V α β m x * y x = eig * y x) →
  (∃ x ∈ Set.Ioo a b, y x ≠ 0) → eig.im < 0 := by sorry
end OMA.S_mo_231646
