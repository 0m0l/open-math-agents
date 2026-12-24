import OMAReductions.R_oeis_a155860_R1_H2_R1_H3_R1

-- Step oeis-a155860.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a155860.R1.H2.R1.H3.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 50 ≤ n → n ≤ 200 → (¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) → ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem OMA.solution : OMA.R_oeis_a155860_R1_H2_R1_H3_R1.H1 := by
  exact OMA.R_oeis_a155860_R1_H2_R1_H3_R1.H1_holds

