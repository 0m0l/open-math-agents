import OMAReductions.R_mse_4887134_R2

/-!
Split the squarefree case according to the number of prime factors.  In the
semiprime case the two local exponents can be compared through the 2-adic and
3-adic valuations of `p*q-1`; with three prime factors one instead compares a
prime with the composite cofactor.
-/

namespace OMA.R_mse_4887134_R2_H1_R1

/-- A squarefree surviving number is not a product of exactly two primes. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → Squarefree (3 * 2^k + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 3 * 2^k + 1 →
      2 ^ Nat.gcd (3 * 2^k) (p-1) ≡ 1 [MOD p]) →
    ∀ p q : ℕ, p.Prime → q.Prime → 3 * 2^k + 1 = p*q → False

/-- A squarefree surviving number does not have three prime factors. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → Squarefree (3 * 2^k + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 3 * 2^k + 1 →
      2 ^ Nat.gcd (3 * 2^k) (p-1) ≡ 1 [MOD p]) →
    ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      p*q*r ∣ 3 * 2^k + 1 → False

theorem main : H1 → H2 → OMA.R_mse_4887134_R2.H1 := by
  intro hsemi htriple k hk hs h
  by_contra hn
  have hpows : 0 < 2^k := pow_pos (by decide) k
  have hN1 : 3 * 2^k + 1 ≠ 1 := by omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hN1
  obtain ⟨m, hm⟩ := hpd
  have hm1 : m ≠ 1 := by
    intro hm1
    subst m
    simp only [mul_one] at hm
    exact hn (hm ▸ hp)
  by_cases hmq : m.Prime
  · exact hsemi k hk hs h p m hp hmq hm
  · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hm1
    obtain ⟨r, hr⟩ := hqd
    have hr1 : r ≠ 1 := by
      intro hr1
      subst r
      simp only [mul_one] at hr
      exact hmq (hr ▸ hq)
    obtain ⟨s, hsprime, hsd⟩ := Nat.exists_prime_and_dvd hr1
    apply htriple k hk hs h p q s hp hq hsprime
    rw [hm, hr]
    simpa only [Nat.mul_assoc] using
      Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl p) (dvd_refl q)) hsd

end OMA.R_mse_4887134_R2_H1_R1
