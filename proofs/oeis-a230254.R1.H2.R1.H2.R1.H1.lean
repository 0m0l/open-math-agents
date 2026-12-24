import OMAReductions.R_oeis_a230254_R1_H2_R1_H2_R1

-- Step oeis-a230254.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a230254.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 1150 < n → n ≤ 1300 → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

theorem OMA.solution : OMA.R_oeis_a230254_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a230254_R1_H2_R1_H2_R1.H1_holds

