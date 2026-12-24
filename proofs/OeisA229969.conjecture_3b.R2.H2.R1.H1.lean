import OMAReductions.R_OeisA229969_conjecture_3b_R2_H2_R1

-- Step OeisA229969.conjecture_3b.R2.H2.R1.H1: hypothesis H1 of reduction OeisA229969.conjecture_3b.R2.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 160 → ¬ 3 ∣ n → ¬ (2 * n - 3).Prime →     ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧       x ∈ ({1, 2, 3} : Finset ℕ) ∧       (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧       (2 * x * y * z + 1).Prime

theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R2_H2_R1.H1 := by
  exact OMA.R_OeisA229969_conjecture_3b_R2_H2_R1.H1_holds

