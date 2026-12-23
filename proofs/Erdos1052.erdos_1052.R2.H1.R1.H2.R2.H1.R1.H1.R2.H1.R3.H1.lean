import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R3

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

private lemma hsp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have := usum n hn.2
  have := hn.1
  omega

private lemma ev {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 0 < padicValNat 2 n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs := hsp hn
  have hself := ppe n hn0
  by_contra ha
  have hodd : ¬ 2 ∣ n := fun h => ha (one_le_padicValNat_of_dvd hn0 h)
  have hd : 2 ^ n.primeFactors.card ∣ 2 := by
    refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left _
      (Nat.prime_two.coprime_iff_not_dvd.2 hodd)) ?_
    rw [← hs, ← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have h2 : ¬ 2 ∣ p := fun h => hodd (h.trans (Nat.dvd_of_mem_primeFactors hp))
    obtain ⟨k, hk⟩ := (Nat.odd_iff.mpr (by omega) : Odd p).pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hc := Nat.le_of_dvd two_pos hd
  rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 by
    by_contra h
    have := Nat.pow_le_pow_right two_pos (show 2 ≤ n.primeFactors.card by omega)
    omega) with hc0 | hc1
  · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty] at hs
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    rw [hp, Finset.prod_singleton] at hs hself
    have h1 : n = 1 := by omega
    rw [h1, Nat.primeFactors_one] at hp
    exact (Finset.singleton_ne_empty p) hp.symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H1_R3.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (ev hn), hn0⟩, ?_⟩
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn0)).mp
    (by
      rw [← hsp hn, ← Finset.prod_const]
      exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hpO => by
        obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpO
        exact (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow).two_dvd).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)) :
      2 ^ (n.primeFactors.erase 2).card ∣ 2 * n)
  rwa [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at h
