import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1_H3_R2

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R1_H3_R2.H2 := by
  intro n ⟨hs, hn⟩
  rw [Erdos1052.properUnitaryDivisors, sum_filter] at hs
  simp_rw [ite_and] at hs
  have h := Nat.multiplicative_factorization (fun m => ∑ d ∈ m.divisors, if d.Coprime (m / d) then d else 0)
    (fun x y h => ?_) (by simp) hn.ne'
  · rw [Nat.divisors, sum_filter, sum_Ico_succ_top hn, Nat.prod_factorization_eq_prod_primeFactors] at h
    refine ⟨hn, (prod_congr rfl fun p hp => ?_).trans (by simpa [two_mul, hs, Nat.div_self hn] using h.symm)⟩
    obtain ⟨hp, h1, h2⟩ := Nat.mem_primeFactors.1 hp
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hp.factorization_pos_of_dvd h2 h1).ne'
    rw [hk, Nat.sum_divisors_prime_pow hp, sum_range_succ, sum_range_succ', sum_eq_zero]
    · simp [hp.pos]
    intro i hi
    rw [Nat.pow_div (by simp at hi; omega) hp.pos, if_neg]
    rw [Nat.coprime_pow_left_iff (by omega), Nat.coprime_pow_right_iff (by simp at hi; omega)]
    exact hp.ne_one ∘ (Nat.coprime_self _).1
  rw [Nat.divisors_mul, mul_def, sum_image fun u hu v hv => h.mul_injOn_divisors hu hv, sum_product, sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have ha := (Nat.mem_divisors.1 ha).1
  have hb := (Nat.mem_divisors.1 hb).1
  have := (h.coprime_dvd_left ha).coprime_dvd_right (Nat.div_dvd_of_dvd hb)
  have := (h.symm.coprime_dvd_left hb).coprime_dvd_right (Nat.div_dvd_of_dvd ha)
  simp only [← Nat.div_mul_div_comm ha hb, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  split_ifs <;> simp_all
