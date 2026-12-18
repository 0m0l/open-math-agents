import OMAStatements.S_oeis_a268593

-- Idea: L turns each prime |x| into x odd or x = ±2, and x not divisible by 3 or x = ±3.
-- A first omega fixes the residues of a, b, c mod 6; a second omega then finishes.
theorem OMA.solution : type_of% @OMA.S_oeis_a268593.main := by
  rintro a b c ⟨ha, hb, hc, -, h5, h6, h1, h2, h3, h4⟩
  have L (x : ℤ) (h : x.natAbs.Prime) : (x % 2 ≠ 0 ∨ x = 2 ∨ x = -2) ∧ (x % 3 ≠ 0 ∨ x = 3 ∨ x = -3) := by
    have := h.eq_one_or_self_of_dvd 2; have := h.eq_one_or_self_of_dvd 3; omega
  have := hc.two_le
  have : (a % 6 = 1 ∨ a % 6 = 5) ∧ (b % 6 = 1 ∨ b % 6 = 5) ∧ (c = 3 ∨ c % 6 = 1 ∨ c % 6 = 5) := by
    have := L a ha; have := L b hb; have := L c hc; have := L _ h1; omega
  have := (L _ h2).2
  have := (L _ h3).2
  have := (L _ h4).2
  have := (L _ h1).2
  omega
