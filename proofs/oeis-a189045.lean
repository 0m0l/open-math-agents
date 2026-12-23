import OMAStatements.S_oeis_a189045

theorem OMA.solution : type_of% @OMA.S_oeis_a189045.main := by
  rintro _ p _ ⟨_, m, k, hk, hm⟩ hp _ rfl rfl
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rcases hp.eq_two_or_odd' with rfl | ⟨r, rfl⟩
  · have : m ≤ 2 := by
      by_contra
      have := Nat.pow_le_pow_left (show 3 ≤ m by omega) (j + 2)
      have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show 2 ≤ j + 2 by omega)
      omega
    interval_cases m <;> simp [pow_succ] at hm <;> omega
  · have : (2 * r + 1) * (2 * r + 1) = 4 * (r * r) + 4 * r + 1 := by ring
    rcases m.even_or_odd with ⟨s, rfl⟩ | h
    · have : 4 ∣ (s + s) ^ (j + 2) := ⟨s ^ 2 * (s + s) ^ j, by ring⟩
      omega
    · obtain ⟨t, _⟩ := h.pow (n := j + 2)
      omega
