import OMAReductions.R_mo_371297_R2

-- Credit: @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_371297_R2.H1 := by
  intro n d hn hd hnot hp
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hd)
  have hm' : 1 < m := by
    have hne : m ≠ 1 := by
      intro e
      exact hnot ⟨k, by simp [e]⟩
    obtain ⟨t, ht⟩ := hm
    omega
  rw [pow_mul, pow_mul] at hp
  have hx : 1 ≤ n ^ (2 ^ k) := one_le_pow₀ (by omega)
  have hy : 1 < (n + 1) ^ (2 ^ k) := one_lt_pow₀ (by omega) (by positivity)
  have hle : n ^ (2 ^ k) ≤ (n ^ (2 ^ k)) ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ hx (show 1 ≤ m by omega)
  have hlt : (n + 1) ^ (2 ^ k) < ((n + 1) ^ (2 ^ k)) ^ m := lt_self_pow₀ hy hm'
  have hdiv : n ^ (2 ^ k) + (n + 1) ^ (2 ^ k) ∣
      (n ^ (2 ^ k)) ^ m + ((n + 1) ^ (2 ^ k)) ^ m := by
    apply Odd.nat_add_dvd_pow_add_pow
    exact hm
  rcases hp.eq_one_or_self_of_dvd _ hdiv with h | h <;> omega
