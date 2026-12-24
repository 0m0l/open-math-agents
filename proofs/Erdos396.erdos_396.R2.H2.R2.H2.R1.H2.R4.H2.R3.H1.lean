import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3.H1 := by
  intro p n i d hp hi hin hdvd
  have hdiv : (n - i) / p = n / p := by
    rcases hdvd with ⟨k, hk⟩
    have hn : n = p * k + i := by omega
    rw [hk, hn, Nat.mul_div_right _ hp.pos, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hi, add_zero]
  rw [hdiv, Nat.div_div_eq_div_mul, ← pow_succ']
