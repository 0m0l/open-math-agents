import OMAReductions.R_oeis_a303401_R1

-- Credit: @kingwarthur

/-! Witnesses for n = 2..200 of P(a) + P(b) + 3^c + 3^d = n, where P(x) = x*(3*x-1)/2,
found by a bounded search checked by the kernel. -/

theorem OMA.solution : OMA.R_oeis_a303401_R1.H1 := by
  have h : ∀ n < 201, 1 < n → ∃ a < 12, ∃ b < 12, ∃ c < 5, ∃ d < 5,
      a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d = n := by decide +kernel
  intro n hn h0
  obtain ⟨a, -, b, -, c, -, d, -, h⟩ := h n (by omega) h0
  exact ⟨a, b, c, d, h⟩
