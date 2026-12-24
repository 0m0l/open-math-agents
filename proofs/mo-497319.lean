import OMAStatements.S_mo_497319

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_497319.main := by
  intro a
  rcases le_or_gt ℵ₀ a with h | h
  · simp [h, Cardinal.add_eq_self h, Cardinal.power_self_eq h]
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp h
  rw [Cardinal.power_natCast, Cardinal.power_natCast]
  simp only [not_le.mpr h, or_false]
  constructor
  · rw [← Nat.cast_add, Nat.cast_inj, Nat.cast_eq_zero]
    omega
  · by_cases hn : n = 0
    · simp [hn]
    rw [← Nat.cast_ofNat (R := Cardinal) (n := 2), ← Nat.cast_pow, ← Nat.cast_pow,
      Nat.cast_inj, Nat.cast_inj, Nat.cast_eq_zero, Nat.pow_left_inj hn]
    simp [hn, eq_comm]
