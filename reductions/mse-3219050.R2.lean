import OMAStatements.S_mse_3219050

/- Reduction credited to @bigdegenenergy. -/

namespace OMA.R_mse_3219050_R2

private theorem twice_le_power (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      decide
    · rw [pow_succ]
      omega

private theorem odd_power_mod_three (k : ℕ) : (2 : ℕ) ^ (2 * k + 1) % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

def H1 : Prop :=
  ∀ n : ℕ, ¬ 3 ∣ n → (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3 ∣ n → 9 < n → (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

/-- Outside the multiples of three, parity or a residue modulo three supplies a proper divisor. -/
theorem h1_proof : H1 := by
  intro n hn hm hp
  have hn3 : n % 3 ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  by_cases hsmall : n ≤ 4
  · interval_cases n <;> norm_num at *
  have hbound := twice_le_power n
  by_cases heven : n % 2 = 0
  · have hpow : (2 : ℕ) ^ n % 2 = 0 := by
      rw [show n = (n - 1) + 1 by omega, pow_succ]
      omega
    have hd : 2 ∣ 2 ^ n + n := Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod, hpow, heven] <;> decide)
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · have hpow := odd_power_mod_three (n / 2)
    rw [show 2 * (n / 2) + 1 = n by omega] at hpow
    by_cases hres : n % 3 = 1
    · have hd : 3 ∣ 2 ^ n + n := Nat.dvd_of_mod_eq_zero (by
        rw [Nat.add_mod, hpow, hres] <;> decide)
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    · have heq : (2 ^ n - n) + n = 2 ^ n := Nat.sub_add_cancel (by omega)
      have hmod := congrArg (fun m : ℕ => m % 3) heq
      change ((2 ^ n - n) + n) % 3 = 2 ^ n % 3 at hmod
      rw [Nat.add_mod, hpow] at hmod
      have hd : 3 ∣ 2 ^ n - n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Nat.dvd_prime hm).mp hd with h | h <;> omega

/-- The only unchecked range is the multiples of three above nine. -/
theorem main : H1 → H2 → type_of% @OMA.S_mse_3219050.main := by
  intro h1 h2 n hm hp
  by_cases hd : 3 ∣ n
  · by_cases hlarge : 9 < n
    · exact (h2 n hd hlarge hm hp).elim
    · have hsmall : n ≤ 9 := by omega
      interval_cases n <;> norm_num at *
  · exact (h1 n hd hm hp).elim

end OMA.R_mse_3219050_R2
