import OMAReductions.R_OeisA229969_conjecture_5a_R1_H2_R1

-- Step OeisA229969.conjecture_5a.R1.H2.R1.H1: hypothesis H1 of reduction OeisA229969.conjecture_5a.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 1005 < n → n ≤ 1155 → n > 5 →     ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧       x ∈ ({2, 6, 10} : Finset ℕ) ∧ (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime

theorem OMA.solution : OMA.R_OeisA229969_conjecture_5a_R1_H2_R1.H1 := by
  exact OMA.R_OeisA229969_conjecture_5a_R1_H2_R1.H1_holds

