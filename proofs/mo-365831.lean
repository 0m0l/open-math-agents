import OMAStatements.S_mo_365831

-- Summability by comparison with the geometric series of norm X; then split off the n = 0 term
-- and let simp match the shifted series via pow_mul and pow_succ.
theorem OMA.solution : type_of% @OMA.S_mo_365831.main := by
  intro X Y hX hY
  have hs : Summable fun n : ℕ => X ^ 2 ^ n / (2 - Y ^ 2 ^ n) := by
    refine .of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg X) hX) fun n => ?_
    have := norm_sub_norm_le (2 : ℂ) (Y ^ 2 ^ n)
    norm_num [hY] at this
    rw [norm_div, norm_pow]
    exact (div_le_self (by positivity) this).trans (pow_le_pow_of_le_one (norm_nonneg X) hX.le Nat.lt_two_pow_self.le)
  simp [OMA.S_mo_365831.f, hs.tsum_eq_zero_add, ← pow_mul, ← pow_succ']
