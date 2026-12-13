import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1.H1 := by
  intro p m a b hp hm ha hb hab hd q hq hqm hm0
  obtain ⟨c, rfl⟩ := hd
  have hc : c ≤ p := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [sq] at hm
    exact (Nat.mul_le_mul_right c hab).trans hm
  have hne := mul_ne_zero_iff.mp hm0
  obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp hne.1
  rcases hq.dvd_mul.mp hqm with hqab | hqc
  · rcases hq.dvd_mul.mp hqab with hqa | hqb
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hqa).trans ha
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hqb).trans hb
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hne.2) hqc).trans hc
