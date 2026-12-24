import OMAReductions.R_OeisA229969_conjecture_3a_R1_H2_R1_H2_R1

-- Step OeisA229969.conjecture_3a.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA229969.conjecture_3a.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 3000 < n → n ≤ 3150 → n > 6 →     ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧       x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime

theorem OMA.solution : OMA.R_OeisA229969_conjecture_3a_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_OeisA229969_conjecture_3a_R1_H2_R1_H2_R1.H1_holds

