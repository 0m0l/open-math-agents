import OMAReductions.R_Erdos249_erdos_249_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos249_erdos_249_R1_H2_R1_H2_R1.H1 := by
  intro q
  refine ⟨8 * q + 4, ?_⟩
  intro k hk
  have hquad : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith
  apply lt_of_lt_of_le _ (hquad k (by omega))
  nlinarith [Nat.mul_le_mul_right k hk]
