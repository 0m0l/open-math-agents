import OMAReductions.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a351206.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a351206.R1.H2.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 420 < n → n ≤ 570 → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

theorem OMA.solution : OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1.H1_holds

