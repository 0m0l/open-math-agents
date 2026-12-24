import OMAStatements.S_mse_3897185

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mse_3897185_R3

/-- In either known case there is an explicit divisor. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (n % 3 = 2 → 3 ∣ (n - 1) ^ n + n) ∧
    (Nat.Prime (n + 1) → n + 1 ∣ (n - 1) ^ n + n)

/-- The remaining case: `n` is not `2` modulo `3` and `n + 1` is composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 3 ≠ 2 → ¬ Nat.Prime (n + 1) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

theorem known_divisibility : H1 := by
  intro n hn
  constructor
  · intro h
    have hc : n ≡ 2 [MOD 3] := by simpa [Nat.ModEq] using h
    have hb : n - 1 ≡ 1 [MOD 3] :=
      Nat.ModEq.sub_right (show 1 ≤ n by omega) (show 1 ≤ (2 : ℕ) by decide) hc
    have hs : (n - 1) ^ n + n ≡ 3 [MOD 3] := by
      simpa using (hb.pow n).add hc
    exact Nat.modEq_zero_iff_dvd.mp (hs.trans (by decide))
  · intro hp
    have hc : (n - 1).Coprime (n + 1) :=
      (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
    have hf : (n - 1) ^ n ≡ 1 [MOD n + 1] := by
      simpa using Nat.ModEq.pow_card_sub_one_eq_one hp hc
    have hz : 1 + n ≡ 0 [MOD n + 1] := by
      rw [Nat.add_comm 1 n]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    exact Nat.modEq_zero_iff_dvd.mp ((hf.add_right n).trans hz)

/-- The two exhibited divisors are strictly below the expression; if neither
condition for these divisors applies, use the complementary case. -/
theorem main : H1 → H2 → type_of% @OMA.S_mse_3897185.main := by
  intro h1 h2 n hn
  have hb : n - 1 ≤ (n - 1) ^ n := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (show 0 < n - 1 by omega) (show 1 ≤ n by omega))
  by_cases hm : n % 3 = 2
  · exact Nat.not_prime_of_dvd_of_lt ((h1 n hn).1 hm) (by decide) (by omega)
  by_cases hp : Nat.Prime (n + 1)
  · exact Nat.not_prime_of_dvd_of_lt ((h1 n hn).2 hp) (by omega) (by omega)
  exact h2 n hn hm hp

end OMA.R_mse_3897185_R3
