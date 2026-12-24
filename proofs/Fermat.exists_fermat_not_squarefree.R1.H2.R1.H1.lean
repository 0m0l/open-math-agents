import OMAReductions.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1

theorem OMA.solution : OMA.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1.H1 := by
  rintro ⟨n, m, _, _, hp, hF, hhalf⟩
  refine ⟨n, m * 2 ^ (n + 2) + 1, hp, hF, hhalf.trans ?_⟩
  apply Nat.pow_sub_one_dvd_pow_sub_one
  refine ⟨2, ?_⟩
  simp only [Nat.add_sub_cancel]
  rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, Nat.mul_assoc]
