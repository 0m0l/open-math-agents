import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R2

/-! Proof of `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R2.H3`. -/

-- Credit: @Lexovian

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R2.H3 := by
  intro c a S hc ha hS hEq
  have hc0 : c ≠ 0 := by obtain ⟨k, hk⟩ := hc; omega
  have h2notc : ¬ 2 ∣ c := by
    intro h
    obtain ⟨k, hk⟩ := hc
    obtain ⟨m, hm⟩ := h
    omega
  have h2not_pf : 2 ∉ c.primeFactors := fun h => h2notc (Nat.dvd_of_mem_primeFactors h)
  have hpf_b : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) hc0, Nat.primeFactors_pow 2 (by omega),
      Nat.prime_two.primeFactors, Finset.singleton_union]
  have hfac_b2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2notc, add_zero]
  have hfac_bq : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hqne2 : q ≠ 2 := fun h => h2not_pf (h ▸ hq)
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqnot2a : ¬ q ∣ 2 ^ a := fun h =>
      hqne2 ((Nat.prime_two.dvd_iff_eq hqprime.ne_one).mp (hqprime.dvd_of_dvd_pow h)).symm
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqnot2a, zero_add]
  have hprod_b : ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    rw [hpf_b, Finset.prod_insert h2not_pf, hfac_b2]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [hfac_bq q hq]
  rw [hprod_b] at hEq
  have hfac_eq := congrArg (fun x : ℕ => x.factorization 2) hEq
  have hne1 : 1 + 2 ^ a ≠ 0 := by positivity
  have hnec : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ≠ 0 :=
    (Finset.prod_pos fun q _ => by positivity).ne'
  have hneS1 : ∏ p ∈ S, (1 + p) ≠ 0 :=
    (Finset.prod_pos fun p _ => by positivity).ne'
  have hneSp : ∏ p ∈ S, p ≠ 0 :=
    (Finset.prod_pos fun p hp => (hS p hp).1.pos).ne'
  have hodd2a : ¬ 2 ∣ 1 + 2 ^ a := by
    have h2p : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    intro h
    obtain ⟨x, hx⟩ := h2p
    obtain ⟨y, hy⟩ := h
    omega
  have hnot2S : ∀ p ∈ S, p.factorization 2 = 0 := by
    intro p hpS
    have hpne2 : p ≠ 2 := by
      intro h2
      have h2b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
      exact (hS p hpS).2 (h2 ▸ h2b)
    exact Nat.factorization_eq_zero_of_not_dvd fun h =>
      hpne2 (((hS p hpS).1.dvd_iff_eq Nat.prime_two.ne_one).mp h)
  have hsum_eq : (∑ p ∈ S, (1 + p).factorization 2) +
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) = a + 1 := by
    rw [Nat.factorization_mul (mul_ne_zero hne1 hnec) hneS1, Finsupp.add_apply,
      Nat.factorization_mul hne1 hnec, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd2a, zero_add,
      Nat.factorization_prod (fun q _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) (mul_ne_zero (by positivity) hc0)) hneSp,
      Finsupp.add_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (mul_ne_zero (by positivity) hc0),
      Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two, hfac_b2,
      Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply,
      Finset.sum_eq_zero hnot2S, add_zero] at hfac_eq
    omega
  refine ⟨hsum_eq, ?_⟩
  have hc_le : c.primeFactors.card ≤
      ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
    calc
      c.primeFactors.card = ∑ _q ∈ c.primeFactors, 1 := by simp
      _ ≤ ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqne2 : q ≠ 2 := fun h => h2not_pf (h ▸ hq)
        have hqodd : Odd q := hqprime.odd_of_ne_two hqne2
        have h2dvd : 2 ∣ 1 + q ^ c.factorization q := by
          obtain ⟨k, hk⟩ := hqodd.pow (n := c.factorization q)
          exact ⟨k + 1, by omega⟩
        exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) h2dvd
  have hS_le : S.card + (S.filter (fun p => p % 4 = 3)).card ≤
      ∑ p ∈ S, (1 + p).factorization 2 := by
    have hsplit_sum : S.card + (S.filter (fun p => p % 4 = 3)).card =
        ∑ p ∈ S, (1 + if p % 4 = 3 then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_boole, Nat.cast_id]
    rw [hsplit_sum]
    refine Finset.sum_le_sum fun p hpS => ?_
    have hpprime : p.Prime := (hS p hpS).1
    have hpne2 : p ≠ 2 := by
      intro h2
      have h2b : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
      exact (hS p hpS).2 (h2 ▸ h2b)
    have hpodd : Odd p := hpprime.odd_of_ne_two hpne2
    split_ifs with hmod
    · have h4dvd : 2 ^ 2 ∣ 1 + p := ⟨(1 + p) / 4, by omega⟩
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd
    · have h2dvd : 2 ∣ 1 + p := by
        obtain ⟨k, hk⟩ := hpodd
        exact ⟨k + 1, by omega⟩
      have h1 : 1 ≤ (1 + p).factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) h2dvd
      omega
  omega
