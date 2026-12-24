import OMAReductions.R_oeis_a303399_R1_H2_R1_H1_R1

-- Step oeis-a303399.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a303399.R1.H2.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 1000 < n → n ≤ 1150 → (n % 5 = 0 ∨ n % 5 = 2) → (¬ ∃ x y : Nat, 4 * (n - 2) + 1 = x * x + y * y) → ∃ a b t x y : Nat, a ≤ b ∧ n = 5 ^ a + 5 ^ b + t ∧ 4 * t + 1 = x * x + y * y

theorem OMA.solution : OMA.R_oeis_a303399_R1_H2_R1_H1_R1.H1 := by
  exact OMA.R_oeis_a303399_R1_H2_R1_H1_R1.H1_holds

