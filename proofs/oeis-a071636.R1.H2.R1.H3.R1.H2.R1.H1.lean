import OMAReductions.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a071636.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a071636.R1.H2.R1.H3.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ k : ℕ, 161 < k → k ≤ 311 → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

theorem OMA.solution : OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1.H1_holds

