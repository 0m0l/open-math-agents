import OMAReductions.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a290935.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a290935.R1.H2.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 420 < n → n ≤ 570 → ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

theorem OMA.solution : OMA.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1.H1_holds

