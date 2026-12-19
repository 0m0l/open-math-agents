import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R2_H3_R1
-- adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3.R2.H1.lean by @weed1231

open OMA.R_Erdos1052_erdos_1052_R1 Finset Nat in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2_H3_R2_H3_R1.H1 := by
  intro n h
  obtain ⟨hp, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [sum_udiv_eq_prod hp.ne'] at hs
  have hn := prod_primeFactors_pow_self hp.ne'
  rw [← factorization_def n prime_two]
  have h2 : 2 ∈ n.primeFactors := by
    by_contra h2
    have hd : ∏ _ ∈ n.primeFactors, 2 ∣ 2 * n := hs ▸ prod_dvd_prod_of_dvd _ _ fun p hq =>
      (odd_one.add_odd ((prime_of_mem_primeFactors hq).odd_of_ne_two
        (by rintro rfl; exact h2 hq)).pow).two_dvd
    have h2n : ¬ 2 ∣ n := fun d => h2 (by simp [d, prime_two, hp.ne'])
    rw [prod_const] at hd
    obtain h0 | h1 : #n.primeFactors = 0 ∨ #n.primeFactors = 1 := by
      by_contra c
      have := (pow_dvd_pow 2 (by omega : 2 ≤ #n.primeFactors)).trans hd
      omega
    · simp [card_eq_zero.1 h0] at hs; omega
    · obtain ⟨p, e⟩ := card_eq_one.1 h1
      simp [e] at hs hn
      have : n = 1 := by omega
      simp [this] at e
  have ha := prime_two.factorization_pos_of_dvd hp.ne' (dvd_of_mem_primeFactors h2)
  have ho := ordProj_mul_ordCompl_eq_self n 2
  rw [← mul_prod_erase _ _ h2] at hs
  have hd : 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 * 2 ^ (n.factorization 2 + 1) := by
    rw [show n / 2 ^ _ * 2 ^ (_ + 1) = 2 * n by rw [pow_succ]; nlinarith, ← hs, add_comm]
    exact dvd_mul_right _ _
  exact ⟨ha, (Coprime.pow_right _ (coprime_two_right.2 (even_pow.2 ⟨even_two, ha.ne'⟩).add_one)).dvd_of_dvd_mul_right hd⟩
