import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators

private lemma prod_unitary_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  obtain ⟨hsum, hpos⟩ := hn
  have hn0 : n ≠ 0 := hpos.ne'
  let U : Finset ℕ := {d ∈ Finset.Ico 1 (n + 1) | d ∣ n ∧ d.Coprime (n / d)}
  have hU_eq : U = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [U, Erdos1052.properUnitaryDivisors, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd1, hdle⟩, hdiv, hcop⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hdle) with hlt | rfl
      · exact Or.inr ⟨⟨hd1, hlt⟩, hdiv, hcop⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨⟨hd1, hlt⟩, hdiv, hcop⟩)
      · exact ⟨⟨hpos, Nat.lt_succ_self _⟩, dvd_rfl, by simp [Nat.div_self hpos]⟩
      · exact ⟨⟨hd1, Nat.lt_succ_of_lt hlt⟩, hdiv, hcop⟩
  have hn_not_mem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    rw [hU_eq, Finset.sum_insert hn_not_mem, hsum]
    ring
  have hprod_eq : ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) =
      ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t, p ^ n.factorization p := by
    rw [Finset.prod_add]
    simp
  rw [hprod_eq, ← hsumU]
  have hfac_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rwa [Finsupp.prod, Nat.support_factorization] at h
  refine Finset.sum_bij (fun t _ => ∏ p ∈ t, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powerset] at ht
    have hprod_split :
        (∏ p ∈ t, p ^ n.factorization p) * (∏ p ∈ n.primeFactors \ t, p ^ n.factorization p) = n := by
      rw [mul_comm, Finset.prod_sdiff ht, hfac_prod]
    have hd_pos : 0 < ∏ p ∈ t, p ^ n.factorization p := by
      apply Finset.prod_pos
      intro p hp
      exact pow_pos (Nat.prime_of_mem_primeFactors (ht hp)).pos _
    have hdiv : (∏ p ∈ t, p ^ n.factorization p) ∣ n := ⟨_, hprod_split.symm⟩
    have hle : ∏ p ∈ t, p ^ n.factorization p ≤ n := Nat.le_of_dvd hpos hdiv
    have hq_eq : n / (∏ p ∈ t, p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors \ t, p ^ n.factorization p := by
      nth_rw 1 [← hprod_split]
      exact Nat.mul_div_cancel_left _ hd_pos
    have hcop : Nat.Coprime (∏ p ∈ t, p ^ n.factorization p)
        (n / (∏ p ∈ t, p ^ n.factorization p)) := by
      rw [hq_eq]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      apply Nat.Coprime.pow
      have hp_pr : p.Prime := (Nat.mem_primeFactors.mp (ht hp)).1
      have hq_pr : q.Prime := (Nat.mem_primeFactors.mp (Finset.sdiff_subset hq)).1
      have hpq : p ≠ q := fun h => by subst h; exact (Finset.mem_sdiff.mp hq).2 hp
      exact hp_pr.coprime_iff_not_dvd.mpr fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hd)
    simp only [U, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hd_pos, Nat.lt_succ_of_le hle⟩, hdiv, hcop⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_powerset] at ht₁ ht₂
    ext p
    constructor
    · intro hp
      have hp_pr : p.Prime := (Nat.mem_primeFactors.mp (ht₁ hp)).1
      have hpos_e : 0 < n.factorization p :=
        hp_pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (ht₁ hp))
      have hpdvd : p ∣ ∏ q ∈ t₁, q ^ n.factorization q :=
        dvd_trans (dvd_pow_self p hpos_e.ne') (Finset.dvd_prod_of_mem _ hp)
      rw [heq] at hpdvd
      obtain ⟨q, hq, hpdvdq⟩ := (hp_pr.prime.dvd_finsetProd_iff _).mp hpdvd
      have hq_pr : q.Prime := (Nat.mem_primeFactors.mp (ht₂ hq)).1
      have hpq := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.dvd_of_dvd_pow hpdvdq)
      rwa [hpq]
    · intro hp
      have hp_pr : p.Prime := (Nat.mem_primeFactors.mp (ht₂ hp)).1
      have hpos_e : 0 < n.factorization p :=
        hp_pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (ht₂ hp))
      have hpdvd : p ∣ ∏ q ∈ t₂, q ^ n.factorization q :=
        dvd_trans (dvd_pow_self p hpos_e.ne') (Finset.dvd_prod_of_mem _ hp)
      rw [← heq] at hpdvd
      obtain ⟨q, hq, hpdvdq⟩ := (hp_pr.prime.dvd_finsetProd_iff _).mp hpdvd
      have hq_pr : q.Prime := (Nat.mem_primeFactors.mp (ht₁ hq)).1
      have hpq := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.dvd_of_dvd_pow hpdvdq)
      rwa [hpq]
  · intro d hd
    simp only [U, Finset.mem_filter, Finset.mem_Ico] at hd
    obtain ⟨⟨hd_pos, _⟩, hdiv, hcop⟩ := hd
    have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd_pos
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hpos hdiv) hd_pos
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdiv hn0), ?_⟩
    have hfac_d : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
      have h := Nat.prod_factorization_pow_eq_self hd0
      rwa [Finsupp.prod, Nat.support_factorization] at h
    nth_rw 2 [← hfac_d]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hp_ndvd_q : ¬ p ∣ n / d := fun hq =>
      hp_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_d hq)
    have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hdiv
    have hfac_sum : n.factorization p = d.factorization p + (n / d).factorization p := by
      nth_rw 1 [← hn_eq]
      rw [Nat.factorization_mul hd0 hq_pos.ne', Finsupp.coe_add, Pi.add_apply]
    have hq_zero : (n / d).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_q
    rw [hfac_sum, hq_zero, add_zero]
  · intro _ _; rfl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hSb _ _ _ _ h19 _ _ _ _ _ _ _ _ _ _ _ _ h274 _ _ _ h274_mod _
  have hn0 : n ≠ 0 := hn.2.ne'
  have h19_pr : Nat.Prime 19 := by decide
  have h274_pr : Nat.Prime 274177 := by norm_num
  have h19_mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h19_pr, h19, hn0⟩
  have h274_mem : 274177 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h274_pr, dvd_trans (dvd_pow_self 274177 (by decide)) h274, hn0⟩
  have h19_not_S : 19 ∉ S := fun h => absurd (hSb 19 h).1 (by decide)
  have h19_ndvd2 : ¬ 19 ^ 2 ∣ n := fun h => h19_not_S ((hS 19).mpr ⟨h19_pr, by decide, h⟩)
  have h19_fac_pos : 0 < n.factorization 19 := h19_pr.factorization_pos_of_dvd hn0 h19
  have h19_fac_lt : n.factorization 19 < 2 := by
    by_contra hge
    exact h19_ndvd2 (dvd_trans (Nat.pow_dvd_pow 19 (Nat.le_of_not_lt hge)) (Nat.ordProj_dvd n 19))
  have h19_fac : n.factorization 19 = 1 :=
    le_antisymm (Nat.lt_succ_iff.mp h19_fac_lt) h19_fac_pos
  have h5_dvd_19 : 5 ∣ 19 ^ n.factorization 19 + 1 := by
    rw [h19_fac]
    decide
  have h5_dvd_274 : 5 ∣ 274177 ^ n.factorization 274177 + 1 := by
    set k := n.factorization 274177
    have hk : k = 4 * (k / 4) + 2 := by
      nth_rw 1 [← Nat.div_add_mod k 4, h274_mod]
    have hbase : 274177 ≡ 2 [MOD 5] := by decide
    have hmod1 : 274177 ^ 4 ≡ 1 [MOD 5] := (hbase.pow 4).trans (by decide)
    have hmod2 : 274177 ^ 2 ≡ 4 [MOD 5] := (hbase.pow 2).trans (by decide)
    have hmod1' : (274177 ^ 4) ^ (k / 4) ≡ 1 [MOD 5] := by
      simpa [one_pow] using hmod1.pow (k / 4)
    have hmodk : 274177 ^ k ≡ 4 [MOD 5] := by
      rw [hk, pow_add, pow_mul]
      exact (hmod1'.mul hmod2).trans (by decide : 1 * 4 ≡ 4 [MOD 5])
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [Nat.add_mod, show 274177 ^ k % 5 = 4 from hmodk]
  have hsub : {19, 274177} ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hdvd_prod : (19 ^ n.factorization 19 + 1) * (274177 ^ n.factorization 274177 + 1) ∣
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p + 1) hsub
    rwa [Finset.prod_pair (by decide : (19 : ℕ) ≠ 274177)] at h
  rw [prod_unitary_eq_two_mul hn] at hdvd_prod
  have h25_dvd_2n : 5 ^ 2 ∣ 2 * n := by
    rw [sq]
    exact dvd_trans (mul_dvd_mul h5_dvd_19 h5_dvd_274) hdvd_prod
  have h25_dvd_n : 5 ^ 2 ∣ n := (by decide : Nat.Coprime (5 ^ 2) 2).dvd_of_dvd_mul_left h25_dvd_2n
  have h5_mem : 5 ∈ S := (hS 5).mpr ⟨by decide, by decide, h25_dvd_n⟩
  exact absurd (hSb 5 h5_mem).1 (by decide)
