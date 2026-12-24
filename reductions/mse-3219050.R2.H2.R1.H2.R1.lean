import OMAReductions.R_mse_3219050_R2_H2_R1

namespace OMA.R_mse_3219050_R2_H2_R1_H2_R1

private lemma two_pow_three_mul_mod7 (q : ℕ) : 2 ^ (3 * q) % 7 = 1 := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [show 3 * (q + 1) = 3 * q + 3 by omega, pow_add, Nat.mul_mod, ih]
    decide

private lemma twice_le_pow2 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; decide
    · rw [pow_succ]; omega

/-- Case `n % 7 ∈ {0, 2, 3}` of `mse-3219050.R2.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ∣ n → 9 < n → Odd n → (n % 7 = 0 ∨ n % 7 = 2 ∨ n % 7 = 3) →
    (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

/-- Case `n % 7 ∈ {4, 5}` of `mse-3219050.R2.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ∣ n → 9 < n → Odd n → (n % 7 = 4 ∨ n % 7 = 5) →
    (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

theorem main : H1 → H2 → OMA.R_mse_3219050_R2_H2_R1.H2 := by
  intro h1 h2 n h3 h9 ho hm hp
  rcases h3 with ⟨q, hq⟩
  have hpow : 2 ^ n % 7 = 1 := by rw [hq]; exact two_pow_three_mul_mod7 q
  have hbound : 2 * n ≤ 2 ^ n := twice_le_pow2 n
  have h7 : n % 7 = 1 ∨ n % 7 = 6 ∨ (n % 7 = 0 ∨ n % 7 = 2 ∨ n % 7 = 3) ∨
      (n % 7 = 4 ∨ n % 7 = 5) := by omega
  rcases h7 with r1 | r6 | r023 | r45
  · have heq : (2 ^ n - n) + n = 2 ^ n := Nat.sub_add_cancel (by omega)
    have hmod := congrArg (fun x : ℕ => x % 7) heq
    change ((2 ^ n - n) + n) % 7 = 2 ^ n % 7 at hmod
    rw [Nat.add_mod, hpow, r1] at hmod
    have hd : 7 ∣ 2 ^ n - n := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hm).mp hd with h | h <;> omega
  · have hd : 7 ∣ 2 ^ n + n := Nat.dvd_of_mod_eq_zero (by
      rw [Nat.add_mod, hpow, r6])
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · exact h1 n ⟨q, hq⟩ h9 ho r023 hm hp
  · exact h2 n ⟨q, hq⟩ h9 ho r45 hm hp

end OMA.R_mse_3219050_R2_H2_R1_H2_R1
