import OMAReductions.R_oeis_a308566_R1

-- Step oeis-a308566.R1.H1: hypothesis H1 of reduction oeis-a308566.R1
-- Credit: @josusanmartin
-- Each n from 1 to 200 has a representation w^2+x(x+1)+4^y 5^z, found by a bounded search checked by the kernel.

theorem OMA.solution : OMA.R_oeis_a308566_R1.H1 := by
  have h : ∀ n < 201, 0 < n → ∃ w < 15, ∃ x < 14, ∃ y < 4, ∃ z < 4,
      w ^ 2 + x * (x + 1) + 4 ^ y * 5 ^ z = n := by decide +kernel
  intro n hn h0
  obtain ⟨w, -, x, -, y, -, z, -, h⟩ := h n (by omega) h0
  exact ⟨w, x, y, z, h⟩
