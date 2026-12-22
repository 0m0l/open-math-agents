import Mathlib

namespace OMA.S_mo_347468

/-- The standard negative definite quadratic form on ℝ^n: Q(v) = -∑ i, (v i)^2. -/
noncomputable def negDefQ (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  -QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (1 : ℝ))

theorem main :
    ∀ n : ℕ, Nonempty
      (CliffordAlgebra (negDefQ (n + 8)) ≃ₐ[ℝ]
        TensorProduct ℝ (CliffordAlgebra (negDefQ n)) (CliffordAlgebra (negDefQ 8))) := by
  sorry

end OMA.S_mo_347468
