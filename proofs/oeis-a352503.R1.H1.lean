import OMAReductions.R_oeis_a352503_R1

-- Step oeis-a352503.R1.H1: hypothesis H1 of reduction oeis-a352503.R1
-- Credit: @josusanmartin
-- A witness with w positive for each n from 1 to 200, found by a bounded search checked by the kernel.

theorem OMA.solution : OMA.R_oeis_a352503_R1.H1 := by
  have h : ∀ n < 201, 0 < n → ∃ w < 6, ∃ x < 5, ∃ y < 4, ∃ z < 4, ∃ t < 3, 0 < w ∧
      n = w ^ 3 + 2 * x ^ 3 + 4 * y ^ 3 + 5 * z ^ 3 + t ^ 6 := by decide +kernel
  intro n hn h0
  obtain ⟨w, -, x, -, y, -, z, -, t, -, h⟩ := h n (by omega) h0
  exact ⟨w, x, y, z, t, h⟩
