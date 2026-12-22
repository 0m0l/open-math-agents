import OMAReductions.R_oeis_a181715_R1

theorem OMA.solution : OMA.R_oeis_a181715_R1.H2 := by
  intro p hp hp3 hprime
  have hp1 : 1 ≤ p - 1 := by omega
  -- Fermat: 2 ^ (p - 1) ≡ 1 (mod p) since p is odd
  have hfermat : 2 ^ (p - 1) % p = 1 := by
    have hcop : Nat.Coprime 2 p :=
      (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    rw [h]
    exact Nat.mod_eq_of_lt (by omega)
  have hdvd : p ∣ 2 ^ (p - 1) * (p - 1) + 1 := by
    have hq := Nat.div_add_mod (2 ^ (p - 1)) p
    rw [hfermat] at hq
    obtain ⟨q, hqdef⟩ : ∃ q, q = 2 ^ (p - 1) / p := ⟨_, rfl⟩
    rw [← hqdef] at hq
    refine ⟨q * (p - 1) + 1, ?_⟩
    rw [← hq]
    have hp' : p - 1 + 1 = p := by omega
    calc (p * q + 1) * (p - 1) + 1
        = p * q * (p - 1) + (p - 1 + 1) := by ring
      _ = p * (q * (p - 1) + 1) := by rw [hp']; ring
  have hbig : p < 2 ^ (p - 1) * (p - 1) + 1 := by
    have h2 : 2 ≤ 2 ^ (p - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 * (p - 1) ≤ 2 ^ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ h2
    omega
  rcases (Nat.dvd_prime hprime).1 hdvd with h | h
  · exact hp.one_lt.ne' h
  · omega
