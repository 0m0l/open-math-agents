import OMAReductions.R_oeis_a303393_R1
-- Step oeis-a303393.R1.H1: hypothesis H1 of reduction oeis-a303393.R1
-- Credit: @muhuuh

/-!
A finite check: for each `1 < n ≤ 300` some `a + b = n` with `a, b` of the form
`x(x+1)/2 + 5^y`, found by a kernel-checked search.
-/

theorem OMA.solution : OMA.R_oeis_a303393_R1.H1 := by
  have h : ∀ n < 301, 1 < n → ∃ y < 4, ∃ v < 4, ∃ x < 24, ∃ u < 24,
      n = x * (x + 1) / 2 + 5 ^ y + (u * (u + 1) / 2 + 5 ^ v) := by decide +kernel
  intro n hn h1
  obtain ⟨y, -, v, -, x, -, u, -, h⟩ := h n (by omega) h1
  exact ⟨_, _, ⟨x, y, rfl⟩, ⟨u, v, rfl⟩, h⟩
