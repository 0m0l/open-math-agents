import OMAStatements.S_oeis_a300712

-- Kernel search: the only quadruple for 7768 is (18, 0, 60, 62).
set_option synthInstance.maxSize 9999 in
theorem s : ∀ x < 89, ∀ y < 89, ∀ m < 7, x = y + 2 * m ^ 2 → IsSquare (3 * x) ∨ IsSquare y → ∀ w < 89, ∀ z ≤ w,
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 7768 → (x, y, z, w) = (18, 0, 60, 62) := by
  decide +kernel

-- a(7768) = 1, but 7768 = 8 * 971 is not 16^k * m for a listed m.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a300712.main) := fun h => by
  have ⟨k, m, hm, hn⟩ := (h.2 7768).1 <| Finset.card_eq_one.2 ⟨_, Finset.ext fun ⟨x, y, z, w⟩ => by
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h, hzw, hsq, m, hm⟩
      have : x < 89 := by nlinarith
      refine s x this y ?_ m ?_ hm hsq w ?_ z hzw h <;> nlinarith
    · rintro ⟨⟩
      simp
      exact ⟨3, rfl⟩⟩
  cases k <;> simp [pow_succ', mul_assoc] at hn hm <;> omega
