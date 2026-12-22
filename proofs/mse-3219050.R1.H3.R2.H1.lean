import OMAReductions.R_mse_3219050_R1_H3_R2

-- Step mse-3219050.R1.H3.R2.H1
-- Credit: @Cameron-Lyons

theorem OMA.solution : OMA.R_mse_3219050_R1_H3_R2.H1 := by
  intro n a d ha hd hodd hdn hp
  obtain ⟨m, rfl⟩ := hdn
  have hpow : 2 ^ (d * m) = (2 ^ m) ^ d := by
    rw [Nat.mul_comm, pow_mul]
  rw [hpow] at hp
  have hdvd : 2 ^ m + a ∣ (2 ^ m) ^ d + a ^ d := hodd.nat_add_dvd_pow_add_pow (2 ^ m) a
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hgt1 : 1 < 2 ^ m + a := by omega
  have hpow2 : 2 ^ m ≤ (2 ^ m) ^ d := Nat.le_self_pow (by omega) (2 ^ m)
  have hpowa : a < a ^ d := lt_self_pow₀ ha hd
  have hlt : 2 ^ m + a < (2 ^ m) ^ d + a ^ d := by omega
  rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
