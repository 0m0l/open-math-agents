import OMAReductions.R_OeisA234246_conjecture_6_R2_H2_R1_H1_R1

-- Step OeisA234246.conjecture_6.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA234246.conjecture_6.R2.H2.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 100 < n → n ≤ 250 → Odd n →     ∃ a b e m : ℕ, Odd a ∧ Odd b ∧       a + 2 ^ (e + 1) * b = n ∧       a.totient + 2 ^ e * b.totient = m * (m + 1)

theorem OMA.solution : OMA.R_OeisA234246_conjecture_6_R2_H2_R1_H1_R1.H1 := by
  exact OMA.R_OeisA234246_conjecture_6_R2_H2_R1_H1_R1.H1_holds

