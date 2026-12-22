import OMAReductions.R_Erdos396_erdos_396_R14_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R14_H2_R1.H1 := by
  intro p x hp h
  obtain ⟨a, ha⟩ := h
  have ha₀ : a ≠ 0 := by
    intro he
    simp [he, Nat.mod_one] at ha
  rw [Nat.centralBinom, two_mul]
  by_contra hn
  have hz := Nat.factorization_eq_zero_of_not_dvd hn
  let b := Nat.log p (x + x) + a + 1
  have hb : Nat.log p (x + x) < b := by unfold b; omega
  rw [Nat.factorization_choose' hp hb] at hz
  apply (Finset.card_pos.mpr ?_).ne' hz
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by unfold b; omega),
    by rwa [← two_mul]⟩⟩
