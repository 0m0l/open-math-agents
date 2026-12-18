import Mathlib

open scoped BigOperators

namespace OMA.S_mo_330412

theorem main :
    ∀ (n : ℕ), Odd n → 2 ≤ n →
      ¬ ∃ A : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
        ∀ x : Fin n → ℝ,
          (Matrix.det (A x)) ^ 2 = (∑ i : Fin n, (x i) ^ 2) ^ n := by
  sorry

end OMA.S_mo_330412
