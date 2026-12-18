import OMAReductions.R_oeis_a352629_R1

-- Step oeis-a352629.R1.H1: hypothesis H1 of reduction oeis-a352629.R1
-- Credit: @josusanmartin
-- Witnesses a b c d for each n up to 200, found by a kernel-checked search.

theorem OMA.solution : OMA.R_oeis_a352629_R1.H1 := by
  have h : ∀ n < 201, ∃ a < 15, ∃ b < 11, ∃ c < 4, ∃ d < 3,
      a ^ 2 + 2 * b ^ 2 + c ^ 4 + 9 * d ^ 4 + 3 * c ^ 2 * d ^ 2 = n := by decide +kernel
  intro n hn
  obtain ⟨a, -, b, -, c, -, d, -, h⟩ := h n (by omega)
  exact ⟨a, b, c, d, h⟩
