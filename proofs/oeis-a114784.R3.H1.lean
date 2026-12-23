import OMAReductions.R_oeis_a114784_R3

-- Credit: @saphitv

open OMA.S_oeis_a114784

theorem OMA.solution : OMA.R_oeis_a114784_R3.H1 := by
  intro n hn hi
  constructor
  · rintro ⟨k, hk, hp⟩
    have hten : 10 ≤ 10 ^ k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 10) hk)
    have hpos : 0 < (10 ^ k - 1) / 9 := by omega
    constructor
    · rintro rfl
      rw [show prime 1 = 2 from Nat.nth_prime_zero_eq_two] at hp
      change Nat.Prime (2 * ((10 ^ k - 1) / 9) * 10 + 2) at hp
      have hd : 2 ∣ 2 * ((10 ^ k - 1) / 9) * 10 + 2 := by omega
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    · rintro rfl
      rw [show prime 3 = 5 from Nat.nth_prime_two_eq_five] at hp
      change Nat.Prime (2 * ((10 ^ k - 1) / 9) * 10 + 5) at hp
      have hd : 5 ∣ 2 * ((10 ^ k - 1) / 9) * 10 + 5 := by omega
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · rintro ⟨h1, h3⟩
    have he : n = 2 := by omega
    subst n
    refine ⟨1, le_rfl, ?_⟩
    rw [show prime 2 = 3 from Nat.nth_prime_one_eq_three]
    exact (by decide : Nat.Prime 23)
