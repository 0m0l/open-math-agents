import Mathlib

/-! # Geometric interpretation of the divergence of the inverse-square normalized gradient
https://mathoverflow.net/questions/417543
-/
namespace OMA.S_mo_417543
noncomputable def divField {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  LinearMap.trace ℝ _ (fderiv ℝ V x).toLinearMap

/-- The divergence of the inverse-square normalized gradient splits into the
    divergence of the unit normal divided by gradient speed, minus the normal
    derivative of gradient speed divided by its square. -/
theorem main : ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
    DifferentiableAt ℝ (gradient F) x → gradient F x ≠ 0 →
    let g := fun y => ‖gradient F y‖
    let ν := fun y => (g y)⁻¹ • gradient F y
    divField (fun y => (g y ^ 2)⁻¹ • gradient F y) x =
      divField ν x / g x - fderiv ℝ g x (ν x) / g x ^ 2 := by sorry
end OMA.S_mo_417543
