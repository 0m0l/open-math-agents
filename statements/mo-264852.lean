import Mathlib

/-!
# Invertibility of the Schur complement A + B C^{-1} B^T
Source: https://mathoverflow.net/questions/264852

For symmetric positive semidefinite real matrices `A` (n x n) and `C` (m x m), with `C`
invertible, and any real n x m matrix `B`, the Schur complement `S = A + B C^{-1} B^T` is
invertible if and only if `ker A ∩ ker B^T = 0`. This is a test that uses only `A` and `B`
(no inversion of `C` is needed to decide it), answering the asker's request for a criterion
in terms of the properties of the given matrices.
-/

namespace OMA.S_mo_264852

open Matrix

theorem main : ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ), A.PosSemidef → C.PosSemidef → IsUnit C.det →
    (IsUnit (A + B * C⁻¹ * Bᵀ).det ↔
      ∀ x : Fin n → ℝ, A *ᵥ x = 0 → Bᵀ *ᵥ x = 0 → x = 0) := by
  sorry

end OMA.S_mo_264852
