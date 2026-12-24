import OMAReductions.R_oeis_a387865_R2_H2_R1

-- Step oeis-a387865.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a387865.R2.H2.R1
-- H1 := ∀ n : ℕ, 5 ≤ n → n ≤ 164 → 4 < n →     ∃ p p' a m : ℕ, IsNextPrime p p' ∧ Odd m ∧ m ≤ 2 ^ (a + 1) ∧ p + p' + 2 ^ a * m = 2 * n

theorem OMA.solution : OMA.R_oeis_a387865_R2_H2_R1.H1 :=
  OMA.R_oeis_a387865_R2_H2_R1.H1_holds
