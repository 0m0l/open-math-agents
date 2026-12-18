import OMAReductions.R_oeis_a362450_R1

-- Step oeis-a362450.R1.H1: hypothesis H1 of reduction oeis-a362450.R1
-- Credit: @58trgrgy2s-oss
-- Finite check: for each n ≤ 8, T n 0 (iterated absolute differences of the divisor-count sequence) is computed in the kernel (values 1,1,1,0,1,1,1,0,0).

theorem OMA.solution : OMA.R_oeis_a362450_R1.H1 := by
  intro n hn
  interval_cases n <;> decide +kernel
