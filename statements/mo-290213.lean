import Mathlib

/-!
# Affine vector fields versus geodesic deviation (Jacobi) fields
Source: https://mathoverflow.net/questions/290213

The asker writes the affine condition `[L_X, ∇_Y] - ∇_{[X,Y]} = 0` for a vector field `X`, notes that
taking `Y = Z = T` (tangent of a geodesic) turns it into the Jacobi (geodesic deviation) equation, and
asks whether the resulting observation is correct: is the deviation vector (a Jacobi field) also an
affine vector field?

Answer: only one direction holds. Affine fields restrict to Jacobi fields along geodesics, but a
deviation vector of a family of geodesics need not come from any affine vector field. We prove this on
the flat torus `T^n = ℝ^n / ℤ^n` (any `n`), written on its universal cover: vector fields are smooth
`ℤ^n`-periodic maps `ℝ^n → ℝ^n`, the Levi-Civita connection of the flat metric is `∇_Y Z = DZ(Y)`,
the Lie derivative is `L_X W = [X, W]` (Mathlib's `VectorField.lieBracket`), geodesics are the lines
`t ↦ p + t v`, and since the curvature vanishes the Jacobi equation along them reads `J'' = 0`.

1. Classification: the affine vector fields of the flat torus are exactly the constant (parallel)
   fields.
2. Hence every affine field restricts to a Jacobi field along every geodesic (the true direction).
3. The deviation vector `J(t) = t w` (`w ≠ 0`) of the family of geodesics `t ↦ p + t (v + s w)`
   through `p` is a Jacobi field, but it is not the restriction of any affine vector field.
-/

open scoped ContDiff

namespace OMA.S_mo_290213

/-- Points of `ℝ^n`, the universal cover of the flat torus `ℝ^n / ℤ^n`. -/
abbrev V (n : ℕ) := Fin n → ℝ

/-- Smooth vector fields on the flat torus: smooth `ℤ^n`-periodic maps `ℝ^n → ℝ^n`. -/
def IsTorusField {n : ℕ} (X : V n → V n) : Prop :=
  ContDiff ℝ ∞ X ∧ ∀ (x : V n) (m : Fin n → ℤ), X (x + fun i => (m i : ℝ)) = X x

/-- The Levi-Civita connection of the flat metric: `∇_Y Z = DZ(Y)`. -/
noncomputable def nabla {n : ℕ} (Y Z : V n → V n) : V n → V n :=
  fun x => fderiv ℝ Z x (Y x)

/-- The affine condition `[L_X, ∇_Y] Z - ∇_{[X,Y]} Z = 0` for all vector fields `Y, Z`,
where `L_X W = [X, W]`. -/
def IsAffine {n : ℕ} (X : V n → V n) : Prop :=
  ∀ Y Z : V n → V n, IsTorusField Y → IsTorusField Z →
    VectorField.lieBracket ℝ X (nabla Y Z) - nabla Y (VectorField.lieBracket ℝ X Z)
      - nabla (VectorField.lieBracket ℝ X Y) Z = 0

theorem main : ∀ n : ℕ,
    (∀ X : V n → V n, IsTorusField X → (IsAffine X ↔ ∃ c : V n, ∀ x, X x = c)) ∧
    (∀ X : V n → V n, IsTorusField X → IsAffine X → ∀ p v : V n, ∀ t : ℝ,
      deriv (deriv fun s : ℝ => X (p + s • v)) t = 0) ∧
    (∀ p v w : V n, v ≠ 0 → w ≠ 0 →
      (∀ t : ℝ, deriv (fun s : ℝ => p + t • (v + s • w)) 0 = t • w) ∧
      (∀ t : ℝ, deriv (deriv fun s : ℝ => s • w) t = 0) ∧
      ¬ ∃ X : V n → V n, IsTorusField X ∧ IsAffine X ∧ ∀ t : ℝ, X (p + t • v) = t • w) := by
  sorry

end OMA.S_mo_290213
