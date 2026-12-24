import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1

-- Credit: @Oceanswave
section
open Nat Finset

private lemma upf {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨h1, h2⟩ := hn
  rw [Erdos1052.properUnitaryDivisors] at h1
  rw [prod_one_add, show 2 * n = ∑ d ∈ {d ∈ Icc 1 n | d ∣ n ∧ d.Coprime (n / d)}, d by
    rw [← Ico_insert_right h2, filter_insert, if_pos ⟨dvd_rfl, by simp [Nat.div_self h2]⟩,
      sum_insert (by simp), h1, two_mul]]
  refine sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (·.primeFactors) (fun T hT => ?_)
    (fun d hd => mem_powerset.2 (primeFactors_mono (mem_filter.1 hd).2.1 h2.ne')) (fun T hT => ?_)
    (fun d hd => ?_) fun _ _ => rfl
  · rw [mem_powerset] at hT
    have hsd := prod_sdiff (f := fun p => p ^ n.factorization p) hT
    rw [← prod_primeFactors_pow_factorization h2.ne'] at hsd
    have hpos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
      prod_pos fun p hp => pow_pos (pos_of_mem_primeFactors (hT hp)) _
    have hdvd := Dvd.intro_left _ hsd
    refine mem_filter.2 ⟨mem_Icc.2 ⟨hpos, le_of_dvd h2 hdvd⟩, hdvd, ?_⟩
    rw [Nat.div_eq_of_eq_mul_left hpos hsd.symm]
    exact Coprime.prod_left fun p hp => Coprime.prod_right fun q hq =>
      coprime_pow_primes _ _ (prime_of_mem_primeFactors (hT hp))
        (prime_of_mem_primeFactors (mem_sdiff.1 hq).1) fun h => (mem_sdiff.1 hq).2 (h ▸ hp)
  · have hT := mem_powerset.1 hT
    ext q
    rw [mem_primeFactors_of_ne_zero (prod_ne_zero_iff.2 fun p hp =>
      pow_ne_zero _ (prime_of_mem_primeFactors (hT hp)).ne_zero),
      and_congr_right (fun hq ↦ hq.prime.dvd_finsetProd_iff _)]
    exact ⟨fun ⟨hq, p, hp, hqp⟩ => (prime_dvd_prime_iff_eq hq (prime_of_mem_primeFactors
      (hT hp))).1 (hq.dvd_of_dvd_pow hqp) ▸ hp, fun hq => ⟨prime_of_mem_primeFactors (hT hq), q,
      hq, dvd_pow_self q (Finsupp.mem_support_iff.1 (hT hq))⟩⟩
  · obtain ⟨-, hdn, hc⟩ := mem_filter.1 hd
    conv_rhs => rw [prod_primeFactors_pow_factorization (ne_zero_of_dvd_ne_zero h2.ne' hdn)]
    refine prod_congr rfl fun p hp => ?_
    obtain ⟨pp, hpd, -⟩ := mem_primeFactors.1 hp
    rw [← Nat.mul_div_cancel' hdn, factorization_mul_apply_of_coprime hc,
      factorization_eq_zero_of_not_dvd fun h => pp.ne_one (eq_one_of_dvd_coprimes hc hpd h),
      add_zero]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R1.H2 := by
  intro n hn h50 hge7
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := upf hn
  have h2 : 2 ∈ n.primeFactors :=
    mem_primeFactors.2 ⟨prime_two, dvd_of_one_le_padicValNat (by omega), hn0⟩
  have key : ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    have (p) (hp : p ∈ n.primeFactors) : 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / (p ^ n.factorization p : ℕ) := by
      have : (p : ℚ) ^ n.factorization p ≠ 0 :=
        pow_ne_zero _ (cast_ne_zero.2 (prime_of_mem_primeFactors hp).ne_zero)
      push_cast; field_simp [this]; ring
    rw [prod_congr rfl this, prod_div_distrib, ← cast_prod, ← cast_prod, hprod,
      ← prod_primeFactors_pow_factorization hn0]
    push_cast
    field_simp [cast_ne_zero.2 hn0]
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_prod_erase _ _ h2, factorization_def n prime_two] at key
    simpa only [cast_ofNat] using key
  · by_contra! h
    have h7 (p) (hp : p ∈ n.primeFactors) : 1 + ((p : ℚ) ^ n.factorization p)⁻¹ ≤ 8 / 7 := by
      have : 7 ≤ p ^ n.factorization p := by
        by_cases hp2 : p = 2
        · subst hp2
          have := (n.factorization 2).lt_two_pow_self
          have := factorization_def n prime_two
          omega
        · exact hge7 p (mem_erase.2 ⟨hp2, hp⟩)
      have : (7 : ℚ) ≤ p ^ n.factorization p := by exact_mod_cast this
      linarith [inv_anti₀ (by norm_num) this]
    have : ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) ≤ (8 / 7) ^ 5 :=
      ((prod_le_prod (fun _ _ => by positivity) h7).trans_eq (prod_const _)).trans
        (pow_le_pow_right₀ (by norm_num) (by have := card_erase_of_mem h2; omega))
    norm_num [key] at this
  · have : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
      rw [← hprod, ← prod_const, ← mul_prod_erase _ _ h2]
      exact dvd_mul_of_dvd_right (prod_dvd_prod_of_dvd _ _ fun p hp => (odd_one.add_odd
        ((prime_of_mem_primeFactors (mem_of_mem_erase hp)).odd_of_ne_two
          (ne_of_mem_erase hp)).pow).two_dvd) _
    have := (padicValNat_dvd_iff_le (by omega)).1 this
    rw [padicValNat.mul two_ne_zero hn0, padicValNat_self] at this
    omega

end
