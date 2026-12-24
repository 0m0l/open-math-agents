import OMAReductions.R_OeisA103151_conjecture_R1_H1_R2_H2_R1

-- Step OeisA103151.conjecture.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction OeisA103151.conjecture.R1.H1.R2.H2.R1
-- Credit: @survexman
-- H1 := ∀ k : ℕ, 101 ≤ 4 * k + 3 → k ≤ 175 → ¬ (4 * k + 3).Prime → ¬ (∃ r : ℕ, r ≤ 97 ∧ r.Prime ∧ r ≠ 2 ∧ ((3 * (4 * k + 3) - 2 * r).Prime ∨ ((3 * (4 * k + 3) - r) / 2).Prime)) → ∃ i j : ℕ, (i + j = k ∧ (6 * i + 1).Prime ∧ (12 * j + 7).Prime) ∨ (i + j + 1 = k ∧ (6 * i + 5).Prime ∧ (12 * j + 11).Prime)

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H1_R2_H2_R1.H1 := by
  exact OMA.R_OeisA103151_conjecture_R1_H1_R2_H2_R1.H1_holds

