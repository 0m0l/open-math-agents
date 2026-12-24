import OMAReductions.R_OeisA262824_conjecture_5_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA262824.conjecture_5.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA262824.conjecture_5.R1.H2.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ m : ℕ, 2000 ≤ m → m ≤ 2150 → m ≠ 2652 → ∃ a b c : ℕ, ∃ t : Fin 6, m = 2 * a ^ 2 + 2 * b ^ 3 + c ^ 3 + 2 * (t : ℕ) * ((t : ℕ) + 1) * (2 * (t : ℕ) ^ 2 + 2 * (t : ℕ) + 1)

theorem OMA.solution : OMA.R_OeisA262824_conjecture_5_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_OeisA262824_conjecture_5_R1_H2_R1_H2_R1_H2_R1.H1_holds

