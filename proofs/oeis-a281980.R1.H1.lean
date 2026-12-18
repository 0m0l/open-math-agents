import OMAReductions.R_oeis_a281980_R1
-- Step oeis-a281980.R1.H1: hypothesis H1 of reduction oeis-a281980.R1
-- Credit: @muhuuh

/-!
A finite check: `a, b` and a term `t = x^4 + y^2` with `x^2 + 24y` a square for each
`n ≤ 250`, found by a kernel-checked search.
-/

theorem OMA.solution : OMA.R_oeis_a281980_R1.H1 := by
  have h : ∀ n < 251, ∃ x < 4, ∃ y < 7, ∃ a < 12, ∃ b < 16,
      n = a ^ 2 + b ^ 2 + (x ^ 4 + y ^ 2) ∧ IsSquare (x ^ 2 + 24 * y) := by decide +kernel
  intro n hn
  obtain ⟨x, -, y, -, a, -, b, -, h, h'⟩ := h n (by omega)
  exact ⟨a, b, _, ⟨x, y, rfl, h'⟩, h⟩
