import Mathlib

namespace OMA.S_mo_102023

/-- Fredholm alternative for general m × n rational linear systems:
    A * x = b has a solution iff b is orthogonal to ker(Aᵀ). -/
theorem main :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (∃ x : Fin n → ℚ, A.mulVec x = b) ↔
      (∀ y : Fin m → ℚ, A.transpose.mulVec y = 0 → dotProduct y b = 0) := by
  sorry

end OMA.S_mo_102023
