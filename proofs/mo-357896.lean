import OMAStatements.S_mo_357896

theorem OMA.solution : type_of% @OMA.S_mo_357896.main := by
  intro s h
  have : Module.Finite ℚ (ℕ →₀ ℚ) := ⟨⟨s, h⟩⟩
  have hf : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ
