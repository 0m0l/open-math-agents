import OMAReductions.R_arxiv_2610_34808_R1

theorem OMA.solution : OMA.R_arxiv_2610_34808_R1.H3 := by
  intro q hq hM s _ n hn
  -- a prime factor p of n with p = q or q ∣ p - 1 (q divides φ n)
  obtain ⟨p, hp, hpn, hpq⟩ : ∃ p, p.Prime ∧ p ∣ n ∧ (p = q ∨ q ∣ p - 1) := by
    have := n.totient_mul_prod_primeFactors ▸ (hn ▸ dvd_mul_left q _).mul_right _
    aesop (add simp [hq.dvd_mul, hq.prime.dvd_finsetProd_iff])
  -- p - 1 ∣ 2^s * q, so p - 1 = 2^a or p - 1 = 2^a * q
  have := hn ▸ Nat.totient_prime hp ▸ Nat.totient_dvd_of_dvd hpn
  simp [Nat.dvd_mul, Nat.dvd_prime_pow Nat.prime_two, Nat.dvd_prime hq] at this
  obtain ⟨a, -, e | e⟩ := this
  · -- p = 2^a + 1: impossible as q % 8 = 7
    rcases hpq with rfl | h
    · rcases a with _|_|a <;> simp [pow_succ] at e <;> omega
    · have := Nat.le_of_dvd two_pos (hq.dvd_of_dvd_pow (e ▸ h)); omega
  · -- p = 2^a * q + 1 shares a factor with 3*5*7*13*19*37*73 (covering set, 2^36 ≡ 1)
    have := Nat.le_mul_of_pos_left q a.two_pow_pos
    exact (by decide : ∀ c < 36, (2^c * 420381167 + 1).gcd 70050435 ≠ 1) (a%36) (by omega)
      ((((ZMod.natCast_eq_natCast_iff (2^a) (2^(a%36)) 70050435).1
        (by push_cast; exact pow_eq_pow_mod a rfl)).mul
          (.of_mul_left (b := 420381167) 8 hM)).add_right 1 |>.gcd_eq ▸
        (show 2^a*q+1 = p by omega) ▸ Nat.coprime_of_lt_prime (by omega) (by omega) hp)
