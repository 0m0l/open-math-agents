import OMAReductions.R_oeis_a350021_R1
-- Step oeis-a350021.R1.H1: hypothesis H1 of reduction oeis-a350021.R1
-- Credit: @muhuuh

/-!
A finite check: `w, y, z, k` with `w^4 + (y + 2 ^ k)^2 + y^2 + z^2 = n` for each
`1 ≤ n ≤ 250`, found by a kernel-checked search.
-/

theorem OMA.solution : OMA.R_oeis_a350021_R1.H1 := by
  have h : ∀ n < 251, 0 < n → ∃ w < 4, ∃ y < 11, ∃ z < 16, ∃ k < 4,
      w ^ 4 + (y + 2 ^ k) ^ 2 + y ^ 2 + z ^ 2 = n := by decide +kernel
  intro n h0 hn
  obtain ⟨w, -, y, -, z, -, k, -, h⟩ := h n (by omega) h0
  exact ⟨w, _, y, z, k, rfl, h⟩
