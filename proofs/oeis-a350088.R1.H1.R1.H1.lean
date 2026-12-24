import OMAReductions.R_oeis_a350088_R1_H1_R1

-- Step oeis-a350088.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a350088.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 128 < n → n ≤ 300 → n % 16 ≠ 0 → ¬ IsSquare n →     ∀ c : ℕ, (c = 4 ∨ c = 8) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + y) % 2 = n % 2 ∧       n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 3 * y ^ 4 + c * z ^ 4

theorem OMA.solution : OMA.R_oeis_a350088_R1_H1_R1.H1 :=
  OMA.R_oeis_a350088_R1_H1_R1.H1_holds
