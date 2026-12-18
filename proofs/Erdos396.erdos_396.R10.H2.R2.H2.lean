import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R2.H2 := by
  intro n p hp
  simp only [two_mul, Nat.centralBinom_eq_two_mul_choose]
  exact (Nat.factorization_choose' hp ((Nat.log_le_self _ _).trans_lt (lt_add_one _))).symm
