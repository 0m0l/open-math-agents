import Mathlib

/-!
Source: https://mathoverflow.net/questions/95582
Credit: @Kay0k1

Frobenius obstruction for equivariant trilinear operations on pure eigenvectors with mismatched output weight. No geometric purity or formality theorem.
-/

namespace OMA.S_mo_95582

theorem main :
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (F : V →ₗ[K] V) (m : V →ₗ[K] V →ₗ[K] V →ₗ[K] V)
    (x y z : V) (a b c d : K), F x = a • x → F y = b • y → F z = c • z →
    F (m x y z) = m (F x) (F y) (F z) → F (m x y z) = d • m x y z →
    d ≠ a * (b * c) → m x y z = 0 := by
  sorry

end OMA.S_mo_95582
