import Mathlib

/-!
# Maximal totally isotropic subspaces over finite fields (Witt index)
Source: https://mathoverflow.net/questions/322251

The asker wants a simple expression for the maximal dimension of a subspace `U` with `U^t A U = 0`
(a totally isotropic subspace, i.e. the Witt index) of a symmetric matrix `A` over a finite field
of odd characteristic.  The claim below is the classical closed formula for a nondegenerate
symmetric `n x n` matrix `A` over a finite field `F` of odd characteristic: the maximal dimension of
a totally isotropic subspace of `F^n` is `n / 2` (integer division), except when `n` is even and
`(-1)^(n/2) * det A` is a non-square, in which case it is `n / 2 - 1`.  So the Witt index is read off
from `n` and one Legendre-type symbol of `det A`.
-/

namespace OMA.S_mo_322251

open Classical in
theorem main : ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F), A.IsSymm → A.det ≠ 0 →
    IsGreatest
      {d : ℕ | ∃ U : Submodule F (Fin n → F), Module.finrank F U = d ∧
        ∀ u ∈ U, ∀ v ∈ U, dotProduct u (A.mulVec v) = 0}
      (n / 2 - (if Even n ∧ ¬ IsSquare ((-1 : F) ^ (n / 2) * A.det) then 1 else 0)) := by
  sorry

end OMA.S_mo_322251
