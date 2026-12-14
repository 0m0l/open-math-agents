import OMAReductions.R_oeis_a306227_R1

-- Step oeis-a306227.R1.H1: hypothesis H1 of reduction oeis-a306227.R1
-- Credit: @josusanmartin
-- Each n from 1 to 200 has a representation w+x^4+T(y)+T(z) with w at most 1, w at most x and y<z,
-- found by a bounded search checked by the kernel.

theorem OMA.solution : OMA.R_oeis_a306227_R1.H1 := by
  have h : ∀ n < 201, 0 < n → ∃ w < 2, ∃ x < 4, ∃ y < 20, ∃ z < 21,
      w ≤ x ∧ y < z ∧ n = w + x ^ 4 + y * (y + 1) / 2 + z * (z + 1) / 2 := by decide +kernel
  intro n hn h0
  obtain ⟨w, hw, x, -, y, -, z, -, h⟩ := h n (by omega) h0
  exact ⟨w, x, y, z, by omega, h⟩
