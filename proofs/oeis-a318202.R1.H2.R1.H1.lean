import OMAReductions.R_oeis_a318202_R1_H2_R1

-- Step oeis-a318202.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a318202.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ p : ℕ, 400 < p → p ≤ 600 → Nat.Prime p → ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c

theorem OMA.solution : OMA.R_oeis_a318202_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a318202_R1_H2_R1.H1_holds

