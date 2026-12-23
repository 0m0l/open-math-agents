import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro c p d hc hd h1 h2
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have e : 2 * (c' + 1) - 1 = 2 * c' + 1 := by omega
  rw [e] at h2
  have e2 : p + d - p = d := by omega
  rw [e2]
  refine ⟨by omega, by nlinarith, by nlinarith, by nlinarith⟩
