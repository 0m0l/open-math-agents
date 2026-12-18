import Mathlib

namespace OMA.S_arxiv_2312_06076

abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

def hsSq {m : ℕ} (A : Mat m) : ℝ :=
  ∑ p : Fin m × Fin m, (A p.1 p.2) ^ 2

/-- A vertical metric is a positive definite symmetric bilinear form on the dual second layer. -/
def vertical {k : ℕ} (g : (Fin k → ℝ) → (Fin k → ℝ) → ℝ) : Prop :=
  (∀ x y, g x y = g y x) ∧
  (∀ x y z, g (x + y) z = g x z + g y z) ∧
  (∀ (c : ℝ) x y, g (c • x) y = c * g x y) ∧
  (∀ x ≠ 0, 0 < g x x)

/-- The infimum over vertical metrics of the normalized Hilbert–Schmidt error on their
unit spheres, written as the infimum of their nonnegative uniform bounds. -/
noncomputable def deviation {m k : ℕ} (J : (Fin k → ℝ) →ₗ[ℝ] Mat m) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ g, vertical g ∧ ∀ x, g x x = 1 →
    Real.sqrt (hsSq (J x * J x + 1) / m) ≤ r}

/-- In orthonormal horizontal coordinates the bracket is specified by the injective
Kaplan map from the vertical dual to the skew-symmetric horizontal matrices. -/
theorem main : ∀ m k : ℕ, 2 ≤ m → 0 < k →
    ∀ J : (Fin k → ℝ) →ₗ[ℝ] Mat m, Function.Injective J →
    (∀ x i j, J x i j = -J x j i) →
    deviation J ≤ Real.sqrt (((m : ℝ) - 2) / m) := by sorry

end OMA.S_arxiv_2312_06076
