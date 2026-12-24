import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R3

private lemma ppe (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  exact Nat.prod_factorization_pow_eq_self hn

private lemma gpf (e : ℕ → ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (he : ∀ p ∈ T, e p ≠ 0) :
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hap := hT a (Finset.mem_insert_self a T)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT' p hp).ne_zero),
      Nat.primeFactors_pow _ (he a (Finset.mem_insert_self a T)), hap.primeFactors,
      ih hT' fun p hp => he p (Finset.mem_insert_of_mem hp)]
    exact (Finset.insert_eq a T).symm

private lemma usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hPp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun p hp => by
    have h := Nat.mem_primeFactors.mp hp
    exact (h.1.factorization_pos_of_dvd h.2.2 h.2.1).ne'
  have hins : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    unfold Erdos1052.properUnitaryDivisors
    rw [← Finset.Ico_insert_right hn, Finset.filter_insert,
      if_pos ⟨dvd_rfl, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩]
  rw [Finset.prod_one_add, add_comm, ← Finset.sum_insert (f := fun d => d) (by simp [Erdos1052.properUnitaryDivisors] : n ∉ _), ← hins]
  symm
  refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    have hsd := Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hT'
    rw [ppe n hn0] at hsd
    have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
      Finset.prod_pos fun p hp => pow_pos (hPp p (hT' hp)).pos _
    have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
    rw [Nat.div_eq_of_eq_mul_left hapos hsd.symm]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hq' := Finset.mem_sdiff.mp hq
    exact Nat.coprime_pow_primes _ _ (hPp p (hT' hp)) (hPp q hq'.1) fun h => hq'.2 (h ▸ hp)
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Finset.mem_filter.mp hd).2.1 hn0)
  · intro T hT
    have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    exact gpf _ T (fun p hp => hPp p (hT' hp)) fun p hp => hPe p (hT' hp)
  · intro d hd
    obtain ⟨hd1, hdn, hcop⟩ := Finset.mem_filter.mp hd
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd1).1; omega
    have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_ne_zero hd0)).ne'
    refine Eq.trans (Finset.prod_congr rfl fun p hp => ?_) (ppe d hd0)
    have hnot : ¬ p ∣ n / d := fun h => (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
      (Nat.dvd_one.mp (Nat.Coprime.gcd_eq_one hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h))
    conv_lhs => rw [← Nat.mul_div_cancel' hdn]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
  · intro T _
    rfl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H1_R3.H3 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    have := usum n hn.2
    have := hn.1
    omega
  have h1 : 2 ^ ∑ p ∈ n.primeFactors, ((if p ≠ 2 then 1 else 0) +
      if p ≠ 2 ∧ n.factorization p = 1 ∧ p % 4 = 3 then 1 else 0) ∣ 2 * n := by
    rw [← hs, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    by_cases hp2 : p = 2
    · simp [hp2]
    · have ho : Odd (p ^ n.factorization p) :=
        ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
      simp only [hp2, ne_eq, not_false_eq_true, true_and, if_true]
      split_ifs with h
      · rw [h.1, pow_one]
        norm_num
        omega
      · simpa using (odd_one.add_odd ho).two_dvd
  have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn0)).mp h1
  rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at h2
  rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter, Finset.filter_ne'] at h2
  omega
