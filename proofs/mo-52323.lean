import OMAStatements.S_mo_52323
/-- Finite matrix checks by `decide` with explicit node swaps, plus Mathlib's `CartanMatrix.B_transpose`. -/
theorem OMA.solution : type_of% @OMA.S_mo_52323.main := by
  refine ⟨?_, ?_, ⟨Equiv.swap 0 1, ?_⟩, ⟨Equiv.swap 0 1, ?_⟩, fun ℓ => CartanMatrix.B_transpose ℓ⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
