import OMAReductions.R_oeis_a343387_R1

theorem OMA.solution : OMA.R_oeis_a343387_R1.H1 := by
  have h : ∀ n < 301, ∃ x < 18, ∃ y < 25, ∃ z < 6, 0 < y ∧ 0 < z ∧
      x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n := by decide +kernel
  intro n hn
  obtain ⟨x, -, y, -, z, -, h⟩ := h n (by omega)
  exact ⟨x, y, z, h⟩
