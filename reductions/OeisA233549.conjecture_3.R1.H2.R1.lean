import OMAReductions.R_OeisA233549_conjecture_3_R1

-- Reduction OeisA233549.conjecture_3.R1.H2.R1 of step OeisA233549.conjecture_3.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA233549_conjecture_3_R1_H2_R1

/-- For even inputs where `p = 2` fails, seek an odd complement. -/
def H1 : Prop :=
  ∀ n : ℕ, 403 < n → Even n →
    ¬ Nat.Prime ((3 * (n - 2).totient) ^ 2 + 1) →
    ∃ p m : ℕ, p.Prime ∧ Odd m ∧ p + m = n ∧
      Nat.Prime (((p + 1) * m.totient) ^ 2 + 1)

/-- For odd inputs where `p = 2` fails, factor out the power of two in the complement. -/
def H2 : Prop :=
  ∀ n : ℕ, 403 < n → Odd n →
    ¬ Nat.Prime ((3 * (n - 2).totient) ^ 2 + 1) →
    ∃ p k m : ℕ, p.Prime ∧ Odd m ∧ p + 2 ^ (k + 1) * m = n ∧
      Nat.Prime (((p + 1) * (2 ^ k * m.totient)) ^ 2 + 1)

private theorem totient_two_pow_mul_odd (k m : ℕ) (hm : Odd m) :
    (2 ^ (k + 1) * m).totient = 2 ^ k * m.totient := by
  have hcoprime : (2 ^ (k + 1)).Coprime m :=
    (Nat.coprime_pow_left_iff (Nat.succ_pos k) 2 m).2 (Nat.coprime_two_left.2 hm)
  rw [Nat.totient_mul hcoprime, Nat.totient_prime_pow_succ Nat.prime_two]
  simp

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_3_R1.H2 := by
  intro h1 h2 n _ _ _ hn
  by_cases htwo : Nat.Prime ((3 * (n - 2).totient) ^ 2 + 1)
  · exact ⟨2, by omega, Nat.prime_two, htwo⟩
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨p, m, hp, hm, hsum, hprime⟩ := h1 n hn heven htwo
    have hm_pos : 0 < m := hm.pos
    have hsub : n - p = m := by omega
    exact ⟨p, by omega, hp, by simpa only [hsub] using hprime⟩
  · obtain ⟨p, k, m, hp, hm, hsum, hprime⟩ := h2 n hn hodd htwo
    have hpos : 0 < 2 ^ (k + 1) * m :=
      Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) hm.pos
    have hsub : n - p = 2 ^ (k + 1) * m := by omega
    exact ⟨p, by omega, hp, by simpa only [hsub, totient_two_pow_mul_odd k m hm] using hprime⟩

end OMA.R_OeisA233549_conjecture_3_R1_H2_R1
