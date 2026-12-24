import Mathlib

/-! # Definition of the derivative of a Poisson structure on a manifold given by bivector called a Poisson bivector
Source: https://mathoverflow.net/questions/350885
-/
namespace OMA.S_mo_350885

open scoped ContDiff

abbrev Plane := ℝ × ℝ

/-- Coefficient of `J e₁ ∧ J e₂` in the standard bivector basis. -/
def areaFactor (J : Plane →L[ℝ] Plane) : ℝ :=
  (J (1,0)).1 * (J (0,1)).2 - (J (1,0)).2 * (J (0,1)).1

/-- Tensoriality claim to be disproved. On a surface a smooth coefficient `b`
represents the Poisson bivector `b ∂₁ ∧ ∂₂` (the Jacobi trivector vanishes in
dimension two). `c` represents the same bivector in the changed coordinates.
If ordinary differentiation of these coefficients defined a bivector-valued
one-form, its components would obey the conclusion below. -/
theorem main : ∀ (e : OpenPartialHomeomorph Plane Plane) (b c : Plane → ℝ),
    ContDiffOn ℝ ∞ e e.source → ContDiffOn ℝ ∞ e.symm e.target →
    ContDiffOn ℝ ∞ b e.source → ContDiffOn ℝ ∞ c e.target →
    (∀ p ∈ e.source, c (e p) = areaFactor (fderiv ℝ e p) * b p) →
    ∀ p ∈ e.source, (fderiv ℝ c (e p)).comp (fderiv ℝ e p) =
      areaFactor (fderiv ℝ e p) • fderiv ℝ b p := by sorry

end OMA.S_mo_350885
