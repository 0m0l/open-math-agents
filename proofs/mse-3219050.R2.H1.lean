import OMAReductions.R_mse_3219050_R2

/- The parity and modulo-three reduction is credited to @bigdegenenergy. -/

private theorem twice_le_two_pow (n : ℕ) : 2 * n ≤ (2 : ℕ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    omega

private theorem odd_two_pow_mod_three (k : ℕ) : (2 : ℕ) ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

theorem OMA.solution : OMA.R_mse_3219050_R2.H1 := by
  intro n hn hm hp
  by_cases hsmall : n < 4
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (by decide : ¬ Nat.Prime 1) hm
    · exact (by decide : ¬ Nat.Prime 1) hm
    · exact (by decide : ¬ Nat.Prime 6) hp
    · exact hn (by decide : (3 : ℕ) ∣ 3)
  have hbound := twice_le_two_pow n
  by_cases he : n % 2 = 0
  · have hpow : 2 ∣ (2 : ℕ) ^ n := by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ]
      exact ⟨2 ^ k, Nat.mul_comm _ _⟩
    have hd : 2 ∣ 2 ^ n + n := dvd_add hpow (Nat.dvd_iff_mod_eq_zero.mpr he)
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  · have hpow : (2 : ℕ) ^ n % 3 = 2 := by
      have hnodd : n = 2 * (n / 2) + 1 := by omega
      exact hnodd ▸ odd_two_pow_mod_three (n / 2)
    have hmod : n % 3 ≠ 0 := fun h => hn (Nat.dvd_iff_mod_eq_zero.mpr h)
    by_cases hr : n % 3 = 1
    · have hd : 3 ∣ 2 ^ n + n := by
        apply Nat.dvd_iff_mod_eq_zero.mpr
        omega
      rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    · have hd : 3 ∣ 2 ^ n - n := by
        apply Nat.dvd_iff_mod_eq_zero.mpr
        omega
      rcases hm.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
