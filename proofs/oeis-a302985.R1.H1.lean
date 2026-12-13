import OMAReductions.R_oeis_a302985_R1

-- Credit: @kingwarthur

/-! Witnesses for n = 4..200 of 2 ^ x + 3 * 2 ^ y + u ^ 2 + 2 * v ^ 2 = n, by a kernel-checked search. -/

theorem OMA.solution : OMA.R_oeis_a302985_R1.H1 := by
  have h : ∀ n < 201, 3 < n → ∃ x < 8, ∃ y < 7, ∃ u < 15, ∃ v < 11,
      2 ^ x + 3 * 2 ^ y + u ^ 2 + 2 * v ^ 2 = n := by decide +kernel
  intro n hn h0
  obtain ⟨x, -, y, -, u, -, v, -, h⟩ := h n (by omega) h0
  exact ⟨x, y, u, v, h⟩
