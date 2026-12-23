import Mathlib

/-!
# Nonnegativity of the determinant on the compact symplectic Lie algebra sp(n)
Source: https://mathoverflow.net/questions/384909
The compact symplectic Lie algebra sp(n) is the set of complex 2n x 2n matrices M that are
skew-Hermitian (M^* = -M) and lie in sp(2n, C) (M^T J + J M = 0, J the standard symplectic form).
The claim is that det M is a nonnegative real number for every such M, which the asker derives
from the eigenvalue pairing (ix_1, ..., ix_n, -ix_1, ..., -ix_n).
-/

namespace OMA.S_mo_384909

open Matrix

/-- The standard symplectic form `[[0, 1], [-1, 0]]` on `ℂ^(n+n)`. -/
def J (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 0 1 (-1) 0

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ),
    Mᴴ = -M → Mᵀ * J n + J n * M = 0 →
    ∃ r : ℝ, 0 ≤ r ∧ M.det = (r : ℂ) := by
  sorry

end OMA.S_mo_384909
