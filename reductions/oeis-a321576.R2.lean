import OMAStatements.S_oeis_a321576

-- A witness at a divisor of the exponent lifts to the whole exponent.
-- Every composite has a semiprime divisor. At that semiprime first test
-- the two smaller Mersenne numbers themselves as explicit witnesses.
namespace OMA.R_oeis_a321576_R2

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (2^p - 1 ≡ 1 [MOD p*p]) →
    ∃ d : ℕ, d ∣ 2^(p*p) - 1 ∧ ¬ (d ≡ 1 [MOD p*p])

def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    (2^p - 1 ≡ 1 [MOD p*q]) → (2^q - 1 ≡ 1 [MOD p*q]) →
    ∃ d : ℕ, d ∣ 2^(p*q) - 1 ∧ ¬ (d ≡ 1 [MOD p*q])

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a321576.main := by
  intro h₁ h₂ n hn hc
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hc
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by rintro rfl; simp_all)
  obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by rintro rfl; simp_all)
  have hdiv : p*q ∣ n := by simpa [hab] using Nat.mul_dvd_mul hpa hqb
  suffices h : ∃ d : ℕ, d ∣ 2^(p*q) - 1 ∧ ¬ (d ≡ 1 [MOD p*q]) by
    obtain ⟨d, hd, hbad⟩ := h
    exact ⟨d, hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hdiv),
      fun he => hbad (he.of_dvd hdiv)⟩
  by_cases hleft : 2^p - 1 ≡ 1 [MOD p*q]
  · by_cases he : p = q
    · subst q
      exact h₁ p hp hleft
    · by_cases hright : 2^q - 1 ≡ 1 [MOD p*q]
      · exact h₂ p q hp hq he hleft hright
      · exact ⟨_, Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left q p), hright⟩
  · exact ⟨_, Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p q), hleft⟩

end OMA.R_oeis_a321576_R2
