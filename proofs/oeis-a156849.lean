import OMAStatements.S_oeis_a156849
-- Credit: @ShoQo
-- Source: https://oeis.org/A156849
-- Each period contributes the same two residues, so advancing the index
-- by two translates the witness by 529.

theorem h : ∀ m, ∃ x : ℕ, x ^ 2 % 23 ^ 2 = 2 ∧ Nat.count (· ^ 2 % 23 ^ 2 = 2) x = m ∧
    x = (1058 * m + 529 + 95 * (-1 : ℚ) ^ m) / 4
  | 0 => ⟨156, by decide +kernel⟩
  | 1 => ⟨373, by decide +kernel⟩
  | m + 2 => by
    have ⟨x, p, q, r⟩ := h m
    have s k : (k + 529) ^ 2 % 23 ^ 2 = k ^ 2 % 23 ^ 2 := by grind
    use x + 529, by grind
    simp only [Nat.count_add', s, q]
    exact ⟨congrArg _ (by decide +kernel), by grind⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a156849.main := by
  have h m : (S_oeis_a156849.a (m + 1) : ℚ) = (1058 * m + 529 + 95 * (-1) ^ m) / 4 := by
    obtain ⟨x, p, rfl, r⟩ := h m
    exact r ▸ congrArg _ (Nat.nth_count p)
  exact ⟨fun | m + 4, _ => by grind, fun | m + 1, _ => by grind⟩
