import OMAReductions.R_oeis_a143225_R1_H2_R1

-- Step oeis-a143225.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a143225.R1.H2.R1
-- Credit: @SudoMichel

/-!
For `n > 500`, every proper prime power `m = p ^ k` in `(n ^ 2, (n + 1) ^ 2)` satisfies `k ≥ 3`
(no square lies strictly between `n ^ 2` and `(n + 1) ^ 2`), and at most one `k`-th power can lie
in `(n ^ 2, (n + 1) ^ 2)` for each `k ≥ 3`. Hence the exponent map `m ↦ m.factorization m.minFac`
injects the filtered set into `Finset.Icc 3 ((n + 1) ^ 2)`. Each term satisfies
`(Real.log p) ^ 2 ≤ 4 * (Real.log (n + 1)) ^ 2 / k ^ 2`, and telescoping
`1 / k ^ 2 ≤ 1 / (k - 1) - 1 / k` bounds `∑_{k=3}^K 1 / k ^ 2 ≤ 1 / 2`, yielding
`2 * (Real.log (n + 1)) ^ 2 ≤ 4 * (Real.log n) ^ 2 = (Real.log (n ^ 2)) ^ 2`.
-/

private lemma primePow_minFac_factorization {m : ℕ} (hpow : IsPrimePow m) (hnp : ¬ m.Prime) :
    m.minFac.Prime ∧ 2 ≤ m.factorization m.minFac ∧ m = m.minFac ^ (m.factorization m.minFac) := by
  rw [isPrimePow_nat_iff] at hpow
  obtain ⟨p, k, hp, hk, rfl⟩ := hpow
  have hmf : (p ^ k).minFac = p := by
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : 2 ≤ p ^ k := le_trans hp2 (Nat.le_self_pow hk.ne' p)
    have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hmp.ne_one
  have hfac : (p ^ k).factorization p = k := by
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnp
      exact absurd hp hnp
    · exact hge
  refine ⟨by rw [hmf]; exact hp, ?_, ?_⟩
  · rw [hmf, hfac]
    exact hk2
  · rw [hmf, hfac]

private lemma exp_ge_three {n m : ℕ} (hlo : n ^ 2 < m) (hhi : m < (n + 1) ^ 2)
    (hpow : IsPrimePow m) (hnp : ¬ m.Prime) :
    3 ≤ m.factorization m.minFac := by
  obtain ⟨_, hk2, hmeq⟩ := primePow_minFac_factorization hpow hnp
  rcases eq_or_lt_of_le hk2 with h2 | hgt
  · rw [← h2] at hmeq
    rw [hmeq] at hlo hhi
    have h1 : n < m.minFac := by nlinarith
    have h2' : m.minFac < n + 1 := by nlinarith
    omega
  · omega

private lemma pow_succ_ge {p k : ℕ} (hk : 3 ≤ k) :
    p ^ k + 3 * p ^ (k - 1) ≤ (p + 1) ^ k := by
  have hk' : k = (k - 3) + 3 := by omega
  have h1 : p ^ (k - 3) ≤ (p + 1) ^ (k - 3) := Nat.pow_le_pow_left (Nat.le_succ p) _
  have h2 : p ^ 3 + 3 * p ^ 2 ≤ (p + 1) ^ 3 := by
    have : (p + 1) ^ 3 = p ^ 3 + 3 * p ^ 2 + 3 * p + 1 := by ring
    omega
  have hlhs : p ^ k + 3 * p ^ (k - 1) = p ^ (k - 3) * (p ^ 3 + 3 * p ^ 2) := by
    have he1 : p ^ k = p ^ (k - 3) * p ^ 3 := by
      conv_lhs => rw [hk', pow_add]
    have he2 : p ^ (k - 1) = p ^ (k - 3) * p ^ 2 := by
      have hk1 : k - 1 = (k - 3) + 2 := by omega
      rw [hk1, pow_add]
    rw [he1, he2]
    ring
  calc p ^ k + 3 * p ^ (k - 1)
      = p ^ (k - 3) * (p ^ 3 + 3 * p ^ 2) := hlhs
    _ ≤ (p + 1) ^ (k - 3) * (p + 1) ^ 3 := Nat.mul_le_mul h1 h2
    _ = (p + 1) ^ k := by rw [← pow_add, ← hk']

private lemma no_two_kth_powers {n p q k : ℕ} (hn : 500 < n) (hp : 2 ≤ p) (hk : 3 ≤ k)
    (hpq : p < q) (hlo : n ^ 2 < p ^ k) (hhi : q ^ k < (n + 1) ^ 2) : False := by
  have h5 : (2 * n + 1) ^ 2 ≤ 5 * n ^ 2 := by nlinarith
  have h5p : 5 * n ^ 2 < 5 * p ^ k := by nlinarith
  have hexp : k ≤ 2 * k - 2 := by omega
  have hpow : p ^ k ≤ p ^ (2 * k - 2) := Nat.pow_le_pow_right (by omega) hexp
  have hsq : (3 * p ^ (k - 1)) ^ 2 = 9 * p ^ (2 * k - 2) := by
    rw [mul_pow, ← pow_mul]
    have hke : (k - 1) * 2 = 2 * k - 2 := by omega
    rw [hke]
    ring
  have hlt_sq : (2 * n + 1) ^ 2 < (3 * p ^ (k - 1)) ^ 2 := by
    rw [hsq]
    omega
  have hlin : 2 * n + 1 ≤ 3 * p ^ (k - 1) := by
    by_contra hgt
    have hlt : 3 * p ^ (k - 1) < 2 * n + 1 := by omega
    have hsq_le : (3 * p ^ (k - 1)) ^ 2 ≤ (2 * n + 1) ^ 2 := Nat.pow_le_pow_left hlt.le 2
    omega
  have hstep : p ^ k + 3 * p ^ (k - 1) ≤ (p + 1) ^ k := pow_succ_ge hk
  have hqpow : (p + 1) ^ k ≤ q ^ k := Nat.pow_le_pow_left hpq k
  have hn1 : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
  omega

private lemma sum_inv_sq_le (K : ℕ) (hK : 3 ≤ K) :
    ∑ k ∈ Finset.Icc 3 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / 2 - 1 / (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base =>
    have : Finset.Icc 3 3 = {3} := rfl
    rw [this, Finset.sum_singleton]
    norm_num
  | succ K hK ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ K + 1)]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + 1)
    have hterm : (1 : ℝ) / (((K + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have h1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
      rw [div_sub_div _ _ hKpos.ne' h1.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem OMA.solution : OMA.R_oeis_a143225_R1_H2_R1.H2 := by
  intro n hn
  let S := (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun m => IsPrimePow m ∧ ¬m.Prime)
  let K := (n + 1) ^ 2
  let expOf : ℕ → ℕ := fun m => m.factorization m.minFac
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlogn1_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hmem_info : ∀ m ∈ S, m.minFac.Prime ∧ 3 ≤ expOf m ∧ expOf m ≤ K ∧
      m = m.minFac ^ expOf m ∧ n ^ 2 < m ∧ m < (n + 1) ^ 2 := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ioo] at hm
    obtain ⟨⟨hlo, hhi⟩, hpow, hnp⟩ := hm
    obtain ⟨hp, _, hmeq⟩ := primePow_minFac_factorization hpow hnp
    have hk3 : 3 ≤ expOf m := exp_ge_three hlo hhi hpow hnp
    have hk_le : expOf m ≤ K := by
      have h1 : expOf m < 2 ^ expOf m := Nat.lt_two_pow_self
      have h2 : 2 ^ expOf m ≤ m.minFac ^ expOf m := Nat.pow_le_pow_left hp.two_le _
      dsimp only [expOf, K] at h1 h2 ⊢
      omega
    exact ⟨hp, hk3, hk_le, hmeq, hlo, hhi⟩
  have hinj : Set.InjOn expOf (S : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    obtain ⟨hp₁, hk₁, _, hmeq₁, hlo₁, hhi₁⟩ := hmem_info m₁ hm₁
    obtain ⟨hp₂, _, _, hmeq₂, hlo₂, hhi₂⟩ := hmem_info m₂ hm₂
    have heq' : expOf m₁ = expOf m₂ := heq
    rcases lt_trichotomy m₁.minFac m₂.minFac with hlt | heqp | hgt
    · exact False.elim (no_two_kth_powers hn hp₁.two_le hk₁ hlt (hmeq₁ ▸ hlo₁)
        (by rw [heq', ← hmeq₂]; exact hhi₂))
    · rw [hmeq₁, hmeq₂, heqp, heq']
    · exact False.elim (no_two_kth_powers hn hp₂.two_le (heq' ▸ hk₁) hgt (hmeq₂ ▸ hlo₂)
        (by rw [← heq', ← hmeq₁]; exact hhi₁))
  have hterm : ∀ m ∈ S,
      (Real.log (m.minFac : ℝ)) ^ 2 ≤
        4 * (Real.log ((n : ℝ) + 1)) ^ 2 * ((1 : ℝ) / ((expOf m : ℝ) ^ 2)) := by
    intro m hm
    obtain ⟨hp, hk3, _, hmeq, _, hhi⟩ := hmem_info m hm
    have hp_pos : (0 : ℝ) < (m.minFac : ℝ) := by exact_mod_cast hp.pos
    have hp_ge1 : (1 : ℝ) ≤ (m.minFac : ℝ) := by exact_mod_cast hp.one_le
    have hlogp_nonneg : 0 ≤ Real.log (m.minFac : ℝ) := Real.log_nonneg hp_ge1
    have hpow_le : ((m.minFac : ℝ)) ^ (expOf m) ≤ ((n : ℝ) + 1) ^ 2 := by
      have : m.minFac ^ expOf m ≤ (n + 1) ^ 2 := by omega
      exact_mod_cast this
    have hlog_le : (expOf m : ℝ) * Real.log (m.minFac : ℝ) ≤ 2 * Real.log ((n : ℝ) + 1) := by
      have h1 := Real.log_le_log (pow_pos hp_pos _) hpow_le
      rw [Real.log_pow, Real.log_pow] at h1
      simpa using h1
    have hk_pos : (0 : ℝ) < (expOf m : ℝ) := by exact_mod_cast (by omega : 0 < expOf m)
    have hdiv : Real.log (m.minFac : ℝ) ≤ 2 * Real.log ((n : ℝ) + 1) / (expOf m : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      linarith
    have hsq : (Real.log (m.minFac : ℝ)) ^ 2 ≤
        (2 * Real.log ((n : ℝ) + 1) / (expOf m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogp_nonneg hdiv 2
    calc (Real.log (m.minFac : ℝ)) ^ 2
        ≤ (2 * Real.log ((n : ℝ) + 1) / (expOf m : ℝ)) ^ 2 := hsq
      _ = 4 * (Real.log ((n : ℝ) + 1)) ^ 2 * ((1 : ℝ) / ((expOf m : ℝ) ^ 2)) := by ring
  have hsub : S.image expOf ⊆ Finset.Icc 3 K := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨_, hk3, hkK, _, _, _⟩ := hmem_info m hm
    exact Finset.mem_Icc.mpr ⟨hk3, hkK⟩
  have hsum_inv : ∑ k ∈ S.image expOf, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / 2 := by
    have h1 : ∑ k ∈ S.image expOf, (1 : ℝ) / ((k : ℝ) ^ 2) ≤
        ∑ k ∈ Finset.Icc 3 K, (1 : ℝ) / ((k : ℝ) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : ∑ k ∈ Finset.Icc 3 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / 2 - 1 / (K : ℝ) :=
      sum_inv_sq_le K (by dsimp [K]; nlinarith)
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by dsimp [K]; nlinarith : 0 < K)
    have hinv_pos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
    linarith
  have hmain : ∑ m ∈ S, (Real.log (m.minFac : ℝ)) ^ 2 ≤ 2 * (Real.log ((n : ℝ) + 1)) ^ 2 := by
    calc ∑ m ∈ S, (Real.log (m.minFac : ℝ)) ^ 2
        ≤ ∑ m ∈ S, 4 * (Real.log ((n : ℝ) + 1)) ^ 2 * ((1 : ℝ) / ((expOf m : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = 4 * (Real.log ((n : ℝ) + 1)) ^ 2 * ∑ m ∈ S, (1 : ℝ) / ((expOf m : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ = 4 * (Real.log ((n : ℝ) + 1)) ^ 2 * ∑ k ∈ S.image expOf, (1 : ℝ) / ((k : ℝ) ^ 2) := by
          rw [Finset.sum_image hinj]
      _ ≤ 4 * (Real.log ((n : ℝ) + 1)) ^ 2 * (1 / 2) := by
          exact mul_le_mul_of_nonneg_left hsum_inv (by positivity)
      _ = 2 * (Real.log ((n : ℝ) + 1)) ^ 2 := by ring
  have hpow34 : ((n : ℝ) + 1) ^ 3 ≤ (n : ℝ) ^ 4 := by
    have hnR : (500 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h2 : (n : ℝ) ^ 2 ≥ 500 * (n : ℝ) := by nlinarith
    have h3 : (n : ℝ) ^ 3 ≥ 500 * (n : ℝ) ^ 2 := by nlinarith
    have h4 : (n : ℝ) ^ 4 ≥ 500 * (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hlog34 : 3 * Real.log ((n : ℝ) + 1) ≤ 4 * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (pow_pos hn1_pos 3) hpow34
    rw [Real.log_pow, Real.log_pow] at h1
    simpa using h1
  have hlog_sq : Real.log ((n ^ 2 : ℕ) : ℝ) = 2 * Real.log (n : ℝ) := by
    push_cast
    rw [Real.log_pow]
    ring
  rw [hlog_sq]
  have hfin : 2 * (Real.log ((n : ℝ) + 1)) ^ 2 ≤ (2 * Real.log (n : ℝ)) ^ 2 := by
    nlinarith
  exact le_trans hmain hfin
