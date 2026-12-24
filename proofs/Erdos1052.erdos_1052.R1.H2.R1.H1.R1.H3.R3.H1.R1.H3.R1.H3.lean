import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R1.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R1.H3.R1
-- Credit: @shtorin
-- Uses the merged unitary divisor-sum lemmas sum_udiv_of_isUnitaryPerfect and sum_udiv_eq_prod of
-- reduction Erdos1052.erdos_1052.R1 (credit: adammcarter); v2_lower adapts Desk5R62905H3.v2_lower from
-- proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R2.H3.lean.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1.H3 := by
  intro n hn S _ _ _ ha _ _ hsum _ _ _ _
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn.2.ne'⟩
  have hprod := R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  refine ⟨?_, fun q hq => ?_, ?_⟩
  · have hall : ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = 2 := by
      rw [Finset.prod_congr rfl fun (p : ℕ) hp => show 1 + 1 / (p : ℚ) ^ n.factorization p =
          (↑(1 + p ^ n.factorization p) : ℚ) / ↑(p ^ n.factorization p) by
        push_cast; field_simp [(Nat.pos_of_mem_primeFactors hp).ne']; ring,
        Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hprod,
        R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne']
      simp [hn.2.ne']
    rw [← Finset.mul_prod_erase _ _ h2, Nat.factorization_def n Nat.prime_two] at hall
    field_simp at hall ⊢
    linarith
  · have := (Nat.ordProj_dvd n q).trans (dvd_mul_left n 2)
    rw [← hprod, ← Finset.mul_prod_erase _ _ h2, Nat.factorization_def n Nat.prime_two,
      ← Finset.mul_prod_erase _ _ hq] at this
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_add_self_right.2 (Nat.coprime_one_right _))
      (by rwa [mul_left_comm])
  · rw [hsum, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hev := (odd_one.add_odd (((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).odd_of_ne_two
      (Finset.ne_of_mem_erase hp)).pow (n := n.factorization p))).two_dvd
    generalize n.factorization p = e at hev ⊢
    refine (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 ?_
    split_ifs with hA hB hB
    all_goals first
      | (obtain ⟨rfl, h⟩ := hB; exact Nat.dvd_of_mod_eq_zero (by norm_num; omega))
      | (obtain ⟨rfl, h⟩ := hA; exact Nat.dvd_of_mod_eq_zero (by norm_num; omega))
      | simpa using hev
