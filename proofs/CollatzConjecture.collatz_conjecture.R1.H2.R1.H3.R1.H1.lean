import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1.H1 := by
  intro o e ho b p
  exact ((by decide +kernel : ∀ i < 41, 0 < i → 3001 ^ i < 1000 ^ i * 2 ^ ((3 ^ i).log2 + 1))
    o b ho).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ((Nat.log2_lt (by positivity)).2 p)))
