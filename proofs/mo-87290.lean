import OMAStatements.S_mo_87290
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_87290.main := by
  refine ⟨X 3 * X 5 * X 0 +
      X 3 * X 6 * X 2 +
      X 4 * X 1 * X 5,
    X 4 * X 6, ?_⟩
  intro R _ a b₁ b₂ f₁ g₁ f₂ g₂ h₁ h₂
  simp only [map_add, map_mul, aeval_X, Matrix.cons_val]
  have h : (f₁ * a + g₁ * b₁) * (f₂ * a + g₂ * b₂) = 1 := by rw [h₁, h₂, one_mul]
  linear_combination h
