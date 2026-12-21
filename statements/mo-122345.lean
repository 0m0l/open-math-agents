import Mathlib

/-!
# An $n \times n$ matrix $A$ is similar to its transpose $A^{\top}$: elementary proof?

Source: https://mathoverflow.net/questions/122345
Credit: @hamehrabi

The result the question names: an n x n matrix A over a field F is similar to its transpose,
in the form the question asks for: an invertible P with A = P Aᵀ P⁻¹.
-/

namespace OMA.S_mo_122345

theorem main : ∀ (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F), ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P.det ∧ A = P * Matrix.transpose A * P⁻¹ := by
  sorry

end OMA.S_mo_122345
