import Mathlib

/-!
# Which matrix decompositions feature permutation matrices?

Source: https://mathoverflow.net/questions/381579
Credit: @marcusbuffett
-/

namespace OMA.S_mo_381579

open scoped BigOperators

open Matrix

/-- Column-pivoted QR works for any real square matrix, including singular
ones. Any ordering of the columns can be chosen before orthogonalization. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)),
      ∃ Q R : Matrix (Fin n) (Fin n) ℝ,
        Qᵀ * Q = 1 ∧ R.IsUpperTriangular ∧ A * σ.permMatrix ℝ = Q * R := by sorry

end OMA.S_mo_381579
