import OMAReductions.R_oeis_a350088_R1_H3_R1

-- Step oeis-a350088.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a350088.R1.H3.R1
-- Credit: @meishijin10086
-- H1 := ∀ n : ℕ, 128 < n → n ≤ 300 → n % 16 ≠ 0 → ¬ IsSquare n →     ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧       n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

theorem OMA.solution : OMA.R_oeis_a350088_R1_H3_R1.H1 :=
  OMA.R_oeis_a350088_R1_H3_R1.H1_holds
