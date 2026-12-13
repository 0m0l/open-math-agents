import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2

-- Step oeis-a000215.R1.H3.R1.H1.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a000215.R1.H3.R1.H1.R1.H1.R2
-- Credit: @58trgrgy2s-oss
-- H1: 16t² + 1 is never a square for t ≥ 1: it lies strictly between (4t)² and (4t+1)².

theorem OMA.solution : OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2.H1 := by
  intro t _ ht s h
  rcases le_or_gt s (4 * t) with hs | hs
  · have : s ^ 2 ≤ (4 * t) ^ 2 := Nat.pow_le_pow_left hs 2
    nlinarith
  · have : (4 * t + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hs 2
    nlinarith
