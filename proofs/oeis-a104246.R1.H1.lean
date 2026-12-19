import OMAReductions.R_oeis_a104246_R1

theorem OMA.solution : OMA.R_oeis_a104246_R1.H1 := by
  have h : ∀ n < 301, ∃ a < 12, ∃ b < a + 1, ∃ c < b + 1, ∃ d < c + 1, ∃ e < d + 1,
      a * (a + 1) * (a + 2) / 6 + b * (b + 1) * (b + 2) / 6 + c * (c + 1) * (c + 2) / 6 +
        d * (d + 1) * (d + 2) / 6 + e * (e + 1) * (e + 2) / 6 = n := by
    decide +kernel
  intro n hn _
  obtain ⟨a, -, b, -, c, -, d, -, e, -, h⟩ := h n (by omega)
  exact ⟨![a, b, c, d, e], by simpa [Fin.sum_univ_five] using h⟩
