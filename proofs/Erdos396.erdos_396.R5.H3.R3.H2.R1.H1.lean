import OMAReductions.R_Erdos396_erdos_396_R5_H3_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R3_H2_R1.H1 := by
  intro p q d hp h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hp.dvd_iff_one_le_factorization (Nat.choose_pos (Nat.le_add_right q q)).ne',
    Nat.factorization_choose' hp (Nat.lt_add_of_pos_right d.succ_pos)]
  exact Finset.card_pos.2 ⟨d, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Nat.pos_of_ne_zero (by rintro rfl; simp [Nat.mod_one] at h), by omega⟩, by omega⟩⟩
