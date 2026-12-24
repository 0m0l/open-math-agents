import OMAReductions.R_OeisA233544_conjecture_2_R1_H2_R1

-- Step OeisA233544.conjecture_2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA233544.conjecture_2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 1 < n → 401 < n → n ≤ 551 →     ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient)

theorem OMA.solution : OMA.R_OeisA233544_conjecture_2_R1_H2_R1.H1 := by
  exact OMA.R_OeisA233544_conjecture_2_R1_H2_R1.H1_holds

