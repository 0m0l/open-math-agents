import OMAReductions.R_oeis_a285786_R1_H2_R1_H2_R1

-- Step oeis-a285786.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a285786.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ k : ℕ, 212 ≤ k → k ≤ 300 → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

theorem OMA.solution : OMA.R_oeis_a285786_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a285786_R1_H2_R1_H2_R1.H1_holds

