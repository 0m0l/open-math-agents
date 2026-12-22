import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H3_R1

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2_H3_R1.H1 := by
  intro a ha he
  subst a
  exact ⟨Nat.factorization_eq_zero_of_not_dvd (by norm_num), by decide⟩

