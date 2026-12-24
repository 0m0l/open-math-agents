import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1_H4_R1

-- Step DensityHypothesis.guth_maynard_zero_density.R1.H3.R1.H4.R1.H3: hypothesis H3 of reduction DensityHypothesis.guth_maynard_zero_density.R1.H3.R1.H4.R1
-- Credit: @Stewasev
-- H3 := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →     (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ ε

private lemma nat_eq_prod_primeFactors (n : ℕ) (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
  have h := (Nat.prod_factorization_pow_eq_self hn).symm
  rwa [Finsupp.prod, Nat.support_factorization] at h

private lemma sigma_zero_eq_prod_primeFactors (n : ℕ) (hn : n ≠ 0) :
    ArithmeticFunction.sigma 0 n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization (ArithmeticFunction.sigma 0) hn,
    Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)

private lemma bernoulli_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (e : ℕ) :
    1 + (e : ℝ) * δ ≤ (1 + δ) ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    push_cast
    calc 1 + ((k : ℝ) + 1) * δ
        ≤ (1 + (k : ℝ) * δ) * (1 + δ) := by
          have : 0 ≤ (k : ℝ) * δ * δ := by positivity
          linarith
      _ ≤ (1 + δ) ^ k * (1 + δ) := by gcongr
      _ = (1 + δ) ^ (k + 1) := by rw [pow_succ]

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H3_R1_H4_R1.H3 := by
  intro ε hε
  have h2ε : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  set δ : ℝ := (2 : ℝ) ^ ε - 1
  have hδ : 0 < δ := sub_pos.mpr h2ε
  set K : ℝ := 1 + 1 / δ
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / δ := by positivity
    linarith
  have hKpos : 0 < K := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / ε))
  refine ⟨K ^ M, pow_pos hKpos M, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [sigma_zero_eq_prod_primeFactors n hn0, Nat.cast_prod]
  have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
    have := congr_arg (fun m : ℕ => (m : ℝ)) (nat_eq_prod_primeFactors n hn0)
    simpa [Nat.cast_prod, Nat.cast_pow] using this
  have hpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    rw [hfac, Real.finsetProd_rpow]
    intro p _
    positivity
  rw [hpow]
  have hterm : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < M then K else 1) * ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
    set e := n.factorization p
    have hrpow : ((p : ℝ) ^ e) ^ ε = ((p : ℝ) ^ ε) ^ e := by
      rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp0, mul_comm, Real.rpow_mul hp0,
        Real.rpow_natCast]
    rw [hrpow]
    split_ifs with hlt
    · have h1 : (1 + δ) ^ e ≤ ((p : ℝ) ^ ε) ^ e := by
        gcongr
        calc (1 + δ : ℝ) = (2 : ℝ) ^ ε := by ring
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 (le_of_lt hε)
      have hbern : (1 : ℝ) + (e : ℝ) * δ ≤ (1 + δ) ^ e := bernoulli_nonneg (le_of_lt hδ) e
      have hke : ((e + 1 : ℕ) : ℝ) ≤ K * (1 + (e : ℝ) * δ) := by
        push_cast
        have hmul : K * (1 + (e : ℝ) * δ) = (e : ℝ) + 1 + (e : ℝ) * δ + 1 / δ := by
          dsimp [K]; field_simp; ring
        rw [hmul]
        have : 0 ≤ (e : ℝ) * δ := by positivity
        have : 0 ≤ 1 / δ := by positivity
        linarith
      calc ((e + 1 : ℕ) : ℝ) ≤ K * (1 + (e : ℝ) * δ) := hke
        _ ≤ K * (1 + δ) ^ e := by gcongr
        _ ≤ K * ((p : ℝ) ^ ε) ^ e := by gcongr
    · rw [one_mul]
      have hMle : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have hMp : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_not_gt hlt
        linarith
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hMle (le_of_lt hε)
      have hnat : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := e))
      calc ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := hnat
        _ ≤ ((p : ℝ) ^ ε) ^ e := by gcongr
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ n.primeFactors, ((if p < M then K else 1) * ((p : ℝ) ^ (n.factorization p)) ^ ε) := by
        refine Finset.prod_le_prod (fun p _ => by positivity) hterm
    _ = (∏ p ∈ n.primeFactors, if p < M then K else 1) *
        ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := Finset.prod_mul_distrib
    _ ≤ K ^ M * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
        gcongr
        rw [← Finset.prod_filter]
        have hcard : (n.primeFactors.filter (· < M)).card ≤ M := by
          calc (n.primeFactors.filter (· < M)).card
              ≤ (Finset.range M).card := by
                refine Finset.card_le_card fun p hp => ?_
                simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
                exact hp.2
            _ = M := Finset.card_range M
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ hK1 hcard
