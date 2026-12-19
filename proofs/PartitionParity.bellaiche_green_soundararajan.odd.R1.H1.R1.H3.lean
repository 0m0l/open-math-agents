import OMAReductions.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1

/-!
# Squarefree density along `24k + 23`

Proves `OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1.H3` by an elementary
quadratic sieve over primes `5 ≤ p ≤ √(48K)`.
-/

private lemma sum_inv_sq_le (M : ℕ) (hM : 4 ≤ M) :
    ∑ d ∈ Finset.Icc 5 M, (1 : ℚ) / (d : ℚ) ^ 2 ≤ 1 / 4 - 1 / (M : ℚ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℚ) < m := by positivity
    have hstep : (1 : ℚ) / ((m : ℚ) + 1) ^ 2 ≤ 1 / (m : ℚ) - 1 / ((m : ℚ) + 1) := by
      rw [div_sub_div _ _ hm_pos.ne' (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1.H3 := by
  refine ⟨1024, fun K hK => ?_⟩
  let S := Finset.Ico K (2 * K)
  let good := S.filter fun k => Squarefree (24 * k + 23)
  let bad := S.filter fun k => ¬Squarefree (24 * k + 23)
  have hsplit : good.card + bad.card = K := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (fun k => Squarefree (24 * k + 23))
    simpa [good, bad, S, Nat.card_Ico, show 2 * K - K = K by omega] using h
  suffices hbad : 2 * bad.card ≤ K by change K ≤ 2 * good.card; omega
  let M := Nat.sqrt (48 * K)
  have hM_sq : M * M ≤ 48 * K := Nat.sqrt_le (48 * K)
  have h4M : 4 * M ≤ K := by nlinarith
  have hM4 : 4 ≤ M := Nat.le_sqrt.mpr (by omega)
  let P := (Finset.Icc 5 M).filter Nat.Prime
  have hbad_sub : bad ⊆ P.biUnion fun p => S.filter fun k => p ^ 2 ∣ 24 * k + 23 := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkS, hnsq⟩
    rcases Finset.mem_Ico.mp hkS with ⟨hk_lo, hk_hi⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨p, hp, hdvd⟩ := hnsq
    have hp2 : p ≠ 2 := by
      intro h; subst h
      have h2 : 2 ∣ 24 * k + 23 := dvd_trans ⟨2, rfl⟩ hdvd
      omega
    have hp3 : p ≠ 3 := by
      intro h; subst h
      have h3 : 3 ∣ 24 * k + 23 := dvd_trans ⟨3, rfl⟩ hdvd
      omega
    have hp4 : p ≠ 4 := by intro h; subst h; revert hp; decide
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hpp_le : p * p ≤ 48 * K :=
      le_trans (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hpM : p ≤ M := Nat.le_sqrt.mpr hpp_le
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpM⟩, hp⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hkS, by simpa [sq] using hdvd⟩
  have hper_prime : ∀ p ∈ P, (S.filter fun k => p ^ 2 ∣ 24 * k + 23).card ≤ K / p ^ 2 + 1 := by
    intro p hpP
    rcases Finset.mem_filter.mp hpP with ⟨hpIcc, hpPrime⟩
    have hp5 : 5 ≤ p := (Finset.mem_Icc.mp hpIcc).1
    have hp_pos : 0 < p ^ 2 := by positivity
    have hp_ndvd : ¬ p ∣ 24 := by
      intro h
      have h24 : 24 = 2 ^ 3 * 3 := by decide
      rw [h24] at h
      rcases hpPrime.dvd_mul.mp h with h2 | h3
      · have : p ∣ 2 := hpPrime.dvd_of_dvd_pow h2
        have := Nat.le_of_dvd (by decide) this
        omega
      · have := Nat.le_of_dvd (by decide) h3
        omega
    have hcop : (p ^ 2).Coprime 24 := (hpPrime.coprime_iff_not_dvd.mpr hp_ndvd).pow_left 2
    have h_inj_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → K ≤ k₁ →
        p ^ 2 ∣ 24 * k₁ + 23 → p ^ 2 ∣ 24 * k₂ + 23 →
        (k₁ - K) / p ^ 2 = (k₂ - K) / p ^ 2 → k₁ = k₂ := by
      intro k₁ k₂ hk12 hKk1 hd1 hd2 hq
      have hdvd24 : p ^ 2 ∣ 24 * (k₂ - k₁) := by
        have hsub : p ^ 2 ∣ (24 * k₂ + 23) - (24 * k₁ + 23) := Nat.dvd_sub hd2 hd1
        have heq : (24 * k₂ + 23) - (24 * k₁ + 23) = 24 * (k₂ - k₁) := by omega
        rwa [heq] at hsub
      have hdvd_k : p ^ 2 ∣ k₂ - k₁ := hcop.dvd_of_dvd_mul_left hdvd24
      have hlt_p2 : k₂ - k₁ < p ^ 2 := by
        have hm1 := Nat.div_add_mod (k₁ - K) (p ^ 2)
        have hm2 := Nat.div_add_mod (k₂ - K) (p ^ 2)
        have hr2 := Nat.mod_lt (k₂ - K) hp_pos
        rw [hq] at hm1
        have h12 : (k₁ - K) % p ^ 2 + (k₂ - k₁) = (k₂ - K) % p ^ 2 := by
          zify [hKk1, hk12, show K ≤ k₂ by omega] at hm1 hm2 ⊢
          linarith
        exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (h12 ▸ hr2)
      have hz := Nat.eq_zero_of_dvd_of_lt hdvd_k hlt_p2
      omega
    calc (S.filter fun k => p ^ 2 ∣ 24 * k + 23).card
        ≤ (Finset.range (K / p ^ 2 + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun k => (k - K) / p ^ 2) ?_ ?_
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨hkS, _⟩
            rcases Finset.mem_Ico.mp hkS with ⟨_, hk_hi⟩
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
          · intro k₁ hk₁ k₂ hk₂ hq
            rcases Finset.mem_filter.mp hk₁ with ⟨hk1S, hd1⟩
            rcases Finset.mem_filter.mp hk₂ with ⟨hk2S, hd2⟩
            have hK1 : K ≤ k₁ := (Finset.mem_Ico.mp hk1S).1
            have hK2 : K ≤ k₂ := (Finset.mem_Ico.mp hk2S).1
            rcases le_total k₁ k₂ with h | h
            · exact h_inj_le h hK1 hd1 hd2 hq
            · exact (h_inj_le h hK2 hd2 hd1 hq.symm).symm
      _ = K / p ^ 2 + 1 := Finset.card_range _
  have hbad_sum : bad.card ≤ (∑ d ∈ Finset.Icc 5 M, K / d ^ 2) + (Finset.Icc 5 M).card := by
    calc bad.card
        ≤ (P.biUnion fun p => S.filter fun k => p ^ 2 ∣ 24 * k + 23).card :=
          Finset.card_le_card hbad_sub
      _ ≤ ∑ p ∈ P, (S.filter fun k => p ^ 2 ∣ 24 * k + 23).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, (K / p ^ 2 + 1) := Finset.sum_le_sum hper_prime
      _ ≤ ∑ d ∈ Finset.Icc 5 M, (K / d ^ 2 + 1) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = (∑ d ∈ Finset.Icc 5 M, K / d ^ 2) + (Finset.Icc 5 M).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_q : 4 * (∑ d ∈ Finset.Icc 5 M, K / d ^ 2) ≤ K := by
    have hq_le : ((∑ d ∈ Finset.Icc 5 M, K / d ^ 2 : ℕ) : ℚ) ≤ (K : ℚ) / 4 := by
      calc ((∑ d ∈ Finset.Icc 5 M, K / d ^ 2 : ℕ) : ℚ)
          = ∑ d ∈ Finset.Icc 5 M, ((K / d ^ 2 : ℕ) : ℚ) := by push_cast; rfl
        _ ≤ ∑ d ∈ Finset.Icc 5 M, (K : ℚ) / (d : ℚ) ^ 2 := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_pos : (0 : ℚ) < (d : ℚ) ^ 2 := by
              have : 5 ≤ d := (Finset.mem_Icc.mp hd).1
              positivity
            rw [le_div_iff₀ hd_pos]
            exact_mod_cast Nat.div_mul_le_self K (d ^ 2)
        _ = (K : ℚ) * ∑ d ∈ Finset.Icc 5 M, (1 : ℚ) / (d : ℚ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            ring
        _ ≤ (K : ℚ) * (1 / 4 - 1 / (M : ℚ)) := by
            exact mul_le_mul_of_nonneg_left (sum_inv_sq_le M hM4) (by positivity)
        _ ≤ (K : ℚ) / 4 := by
            have : (0 : ℚ) ≤ 1 / (M : ℚ) := by positivity
            nlinarith
    have hq4 : ((4 * ∑ d ∈ Finset.Icc 5 M, K / d ^ 2 : ℕ) : ℚ) ≤ (K : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    exact_mod_cast hq4
  have hIcc_le : (Finset.Icc 5 M).card ≤ M := by
    rw [Nat.card_Icc]; omega
  omega
