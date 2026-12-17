import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3.H2 := fun o e _ b h =>
  ((by decide +kernel : ∀ o < 971, 300001 ^ o < 2 ^ ((3 ^ o).log2 + 1) * 100000 ^ o) o b).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ((Nat.log2_lt (by simp)).2 h)))
