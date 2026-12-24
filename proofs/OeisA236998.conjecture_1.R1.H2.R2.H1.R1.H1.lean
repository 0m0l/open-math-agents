import OMAReductions.R_OeisA236998_conjecture_1_R1_H2_R2_H1_R1

-- Step OeisA236998.conjecture_1.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction OeisA236998.conjecture_1.R1.H2.R2.H1.R1
-- Credit: @meishijin10086
-- H1 := ∀ m : ℕ, 100 < m → m ≤ 250 → ¬ 2 ∣ m →     ∃ x y : ℕ, 0 < x ∧ x < y ∧ x + y = m ∧ IsSquare (x.totient * y.totient)

theorem OMA.solution : OMA.R_OeisA236998_conjecture_1_R1_H2_R2_H1_R1.H1 :=
  OMA.R_OeisA236998_conjecture_1_R1_H2_R2_H1_R1.H1_holds
