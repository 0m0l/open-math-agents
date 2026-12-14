import OMAReductions.R_oeis_a303235_R1

-- Credit: @kingwarthur

/-! For each n a quadruple (x, y, a, b) is found by a bounded search checked by the kernel. -/

theorem OMA.solution : OMA.R_oeis_a303235_R1.H1 := by
  have h : ∀ n < 201, 1 < n → ∃ x < 8, ∃ y < 8, ∃ a < 20, ∃ b < 20, x ≤ y ∧
      n = 2 ^ x + 2 ^ y + a * (a + 1) / 2 + b * (b + 1) / 2 := by decide +kernel
  intro n hn h0
  obtain ⟨x, -, y, -, a, -, b, -, h⟩ := h n (by omega) h0
  exact ⟨x, y, a, b, h⟩
