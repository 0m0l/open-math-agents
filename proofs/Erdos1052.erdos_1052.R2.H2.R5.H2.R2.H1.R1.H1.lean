import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2_H1_R1

/-! The seed at an even exponent is a square plus one. Its prime factors
cannot be three modulo four, so only the fixed odd core supplies Mersenne primes. -/
-- Credit: @Rexarrior, @bennybuoy
-- Uses: sigma_power_two_times from the immediate ancestor R5.H2.R2, PR #75569.

private lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2_H1_R1.H1 := by
  intro c hc
  let D := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have pos : 0 < D := Finset.prod_pos fun p _ => by positivity
  refine ⟨D.primeFactors.card, ?_⟩
  intro m hm
  dsimp only
  rw [sigma_power_two_times (by omega : 0 < 2*m) hc hc.pos.ne']
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hmem,hone⟩ := Finset.mem_filter.mp hq
  have prime := Nat.prime_of_mem_primeFactors hmem
  refine Nat.mem_primeFactors.mpr ⟨prime, ?_, pos.ne'⟩
  rcases prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hmem) with hseed | hd
  · exfalso
    have pure := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    rw [hone,mul_one] at pure
    have exp : 2 ≤ (1+q).factorization 2 := by
      by_contra! hh
      have step := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show (1+q).factorization 2 ≤ 1 by omega)
      have := prime.two_le
      omega
    have four : 4 ∣ 1+q := pure ▸ pow_dvd_pow 2 exp
    have hz : (2 : ZMod q)^(2*m) + 1 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff _ q).mpr hseed
    rw [Nat.mul_comm 2 m,pow_mul] at hz
    let : Fact q.Prime := ⟨prime⟩
    have excl := ZMod.mod_four_ne_three_of_sq_eq_neg_one
      (show ((2:ZMod q)^m)^2 = -1 by linear_combination hz)
    omega
  · exact hd
