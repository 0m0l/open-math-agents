import OMAStatements.S_mo_299771

-- Counterexample (from the comments): Y = (X1+X2, X1+X3, X1+X4) and Y = (X1+X2, X2+X3, X1+X3)
-- have the same covariance matrix [[2,1,1],[1,2,1],[1,1,2]], but the first matrix has a column
-- of ones and the second has none, so no column permutation maps one to the other.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299771.main) := by
  intro h
  obtain ⟨σ, hσ⟩ := h 3 4 !![1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1] !![1, 1, 0, 0; 0, 1, 1, 0; 1, 0, 1, 0]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp) (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four])
  have key : ∀ j : Fin 4, ∃ i : Fin 3,
      (!![1, 1, 0, 0; 0, 1, 1, 0; 1, 0, 1, 0] : Matrix (Fin 3) (Fin 4) ℕ) i j = 0 := by
    decide
  obtain ⟨i, hi⟩ := key (σ.symm 0)
  rw [hσ i, Equiv.apply_symm_apply] at hi
  fin_cases i <;> simp at hi
