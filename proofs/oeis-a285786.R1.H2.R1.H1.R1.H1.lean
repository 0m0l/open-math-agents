import OMAReductions.R_oeis_a285786_R1_H2_R1_H1_R1

-- Step oeis-a285786.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a285786.R1.H2.R1.H1.R1
-- Credit: @meishijin10086
-- H1 := ∀ k : ℕ, 212 ≤ k → k ≤ 300 → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

theorem OMA.solution : OMA.R_oeis_a285786_R1_H2_R1_H1_R1.H1 :=
  OMA.R_oeis_a285786_R1_H2_R1_H1_R1.H1_holds
