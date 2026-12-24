import OMAReductions.R_Erdos261_erdos_261_parts_ii_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R2.H2 := by
  intro a k b
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, show a + (k+1) = a+1+k by omega,
      Nat.add_sub_cancel_right]
    have h := ih (a+1)
    have scale : (2 : ℕ)^(k+1) * (a+2) =
        2^k * (a+1+2) + 2^k * (a+1) := by ring
    rw [scale]
    split <;> omega
