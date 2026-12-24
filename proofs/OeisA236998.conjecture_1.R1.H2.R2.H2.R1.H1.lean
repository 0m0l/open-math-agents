import OMAReductions.R_OeisA236998_conjecture_1_R1_H2_R2_H2_R1

-- Step OeisA236998.conjecture_1.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction OeisA236998.conjecture_1.R1.H2.R2.H2.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 10 < m → m ≤ 170 → ¬ 2 ∣ m → m ≠ 19 →     ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (2 * (x.totient * y.totient))

theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R1_H2_R2_H2_R1.H1 := by
  exact OMA.R_OeisA236998_conjecture_1_R1_H2_R2_H2_R1.H1_holds

