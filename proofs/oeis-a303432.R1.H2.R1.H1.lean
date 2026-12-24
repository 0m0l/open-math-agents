import OMAReductions.R_oeis_a303432_R1_H2_R1

-- Step oeis-a303432.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a303432.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 10000 < n → n ≤ 10150 →     (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧     (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧     (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d)

theorem OMA.solution : OMA.R_oeis_a303432_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a303432_R1_H2_R1.H1_holds
