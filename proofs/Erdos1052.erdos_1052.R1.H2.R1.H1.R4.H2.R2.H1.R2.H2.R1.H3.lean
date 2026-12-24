import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2_H2_R1.H3 :=
  by
    intro n hn _ _ _ _ h10
    have hpos : 0 < n := hn.2
    have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
    have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hpos.ne'⟩
    have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have hsplit : (1 + 2 ^ padicValNat 2 n) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
      rw [← hfac2, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
    refine ⟨?_, fun q hq => ?_, ?_⟩
    · have h0 (p) (hp : p ∈ n.primeFactors) : (p : ℚ) ^ n.factorization p ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hp).ne')
      have hq_all : ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = 2 := by
        rw [Finset.prod_congr rfl fun p hp => one_add_div (h0 p hp), Finset.prod_div_distrib,
          div_eq_iff (Finset.prod_ne_zero_iff.2 h0)]
        have := congrArg (Nat.cast : ℕ → ℚ) (hprod.trans (congrArg (2 * ·) hself.symm))
        push_cast at this
        simpa [add_comm] using this
      rw [← Finset.mul_prod_erase _ _ h2mem, hfac2] at hq_all
      push_cast at hq_all
      generalize ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = Z at hq_all ⊢
      rw [eq_div_iff (by positivity)]
      field_simp at hq_all
      linarith
    · have hqdvd : q ^ n.factorization q ∣ 2 * n :=
        (Nat.ordProj_dvd n q).trans (dvd_mul_left n 2)
      rw [← hsplit, ← Finset.mul_prod_erase _ _ hq, mul_left_comm] at hqdvd
      exact (Nat.coprime_add_self_right.2 (Nat.coprime_one_right _)).dvd_of_dvd_mul_left hqdvd
    · have hndvd_ferm : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
        have := dvd_pow_self 2 (show padicValNat 2 n ≠ 0 by omega)
        omega
      have hv := congrArg (fun m : ℕ => m.factorization 2) hprod
      rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
        Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self,
        ← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hv
      have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
        rw [hfac2]; exact Nat.factorization_eq_zero_of_not_dvd hndvd_ferm
      rw [hodd2, zero_add, hfac2] at hv
      have hbal : padicValNat 2 n + 1 =
          ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by omega
      rw [hbal, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have key : ∀ k, 2 ^ k ∣ 1 + p ^ n.factorization p → k ≤ (1 + p ^ n.factorization p).factorization 2 :=
        fun k hk => (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hk
      have h1 : 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
        have hd2 : 2 ∣ 1 + p ^ n.factorization p := by
          rw [add_comm, ← even_iff_two_dvd]
          exact ((hpp.odd_of_ne_two hp2).pow).add_one
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hd2
      by_cases h4 : n.factorization p = 1 ∧ p % 4 = 3
      · by_cases h8 : n.factorization p = 1 ∧ p % 8 = 7
        · rw [if_pos h4, if_pos h8]
          have hd8 : 2 ^ 3 ∣ 1 + p ^ n.factorization p := by
            rw [h8.1, pow_one]; exact Nat.dvd_of_mod_eq_zero (by norm_num; omega)
          have := key 3 hd8; omega
        · rw [if_pos h4, if_neg h8]
          have hd4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p := by
            rw [h4.1, pow_one]; exact Nat.dvd_of_mod_eq_zero (by norm_num; omega)
          have := key 2 hd4; omega
      · have h8 : ¬ (n.factorization p = 1 ∧ p % 8 = 7) := fun ⟨he, hm⟩ => h4 ⟨he, by omega⟩
        rw [if_neg h4, if_neg h8]
        omega
