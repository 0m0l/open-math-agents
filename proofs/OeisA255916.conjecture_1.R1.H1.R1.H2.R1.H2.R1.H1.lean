import OMAReductions.R_OeisA255916_conjecture_1_R1_H1_R1_H2_R1_H2_R1

-- Step OeisA255916.conjecture_1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA255916.conjecture_1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 8168 < n → n ≤ 8468 → Odd n → ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44

theorem OMA.solution : OMA.R_OeisA255916_conjecture_1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_OeisA255916_conjecture_1_R1_H1_R1_H2_R1_H2_R1.H1_holds

