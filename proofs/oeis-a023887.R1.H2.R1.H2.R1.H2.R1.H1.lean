import OMAReductions.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a023887.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction
-- oeis-a023887.R1.H2.R1.H2.R1.H2.R1
-- Credit: @eraZnus
-- 1 + 3^9 + 3^18 = 387440173 = 109 * 3554497.

theorem OMA.solution : OMA.R_oeis_a023887_R1_H2_R1_H2_R1_H2_R1.H1 := by
  apply Nat.not_prime_of_dvd_of_lt (m := 109)
  · decide +kernel
  · decide +kernel
  · decide +kernel
