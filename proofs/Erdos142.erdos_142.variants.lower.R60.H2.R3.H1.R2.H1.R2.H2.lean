import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R60.H2.R3.H1.R2.H1.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H2.R3.H1.R2.H1.R2
-- Credit: @longvvy
-- H2 :=

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R3_H1_R2_H1_R2.H2 := by
  intro d C hd hC
  refine ⟨C * (2 : ℝ) ^ d / d, by positivity, ?_⟩
  intro A hA t ht
  set S := A.filter (fun n : ℕ => t ≤ Real.log (n : ℝ))
  have hS_pos : ∀ n ∈ S, 2 ≤ n := by
    intro n hn
    have hlog : 1 ≤ Real.log (n : ℝ) := ht.trans (Finset.mem_filter.mp hn).2
    by_contra hn2
    have hle1 : n ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
    · simp at hlog
      linarith
    · simp at hlog
      linarith
  have hlog2_lt_one : Real.log 2 < 1 := by
    have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have := Real.log_lt_log (by positivity) hexp
    simpa [Real.log_exp] using this
  have hS_j : ∀ n ∈ S, 1 ≤ Nat.log 2 n ∧ t / 2 ≤ (Nat.log 2 n : ℝ) := by
    intro n hn
    have hn2 := hS_pos n hn
    have hlog_ge : 1 ≤ Nat.log 2 n := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
      simpa using hn2
    have hlt_pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have ht_lt : t < ((Nat.log 2 n : ℝ) + 1) := by
      have h1 : t ≤ Real.log (n : ℝ) := (Finset.mem_filter.mp hn).2
      have h2 : Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) := by
        apply Real.log_lt_log (by exact_mod_cast (by omega : 0 < n))
        exact_mod_cast hlt_pow
      have h3 : Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) = ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
        rw [Real.log_pow]
        push_cast
        ring
      have h4 : ((Nat.log 2 n : ℝ) + 1) * Real.log 2 < (Nat.log 2 n : ℝ) + 1 := by
        nlinarith [show (0 : ℝ) < (Nat.log 2 n : ℝ) + 1 by positivity]
      linarith
    refine ⟨hlog_ge, ?_⟩
    have h1r : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog_ge
    by_cases ht2 : t ≤ 2
    · linarith
    · linarith
  let J := S.image (Nat.log 2)
  have hsum_eq : ∑ n ∈ S, (n : ℝ)⁻¹ =
      ∑ j ∈ J, ∑ n ∈ S.filter (fun n => Nat.log 2 n = j), (n : ℝ)⁻¹ := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem _ hn) _
  have hfiber_le : ∀ j ∈ J,
      ∑ n ∈ S.filter (fun n => Nat.log 2 n = j), (n : ℝ)⁻¹ ≤
        C * ((j : ℝ) + 1) ^ (-(1 + d)) := by
    intro j hj
    have hsub : S.filter (fun n => Nat.log 2 n = j) ⊆
        A.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, hlogn⟩
      have hnA : n ∈ A := (Finset.mem_filter.mp hnS).1
      have hn0 : n ≠ 0 := by have := hS_pos n hnS; omega
      refine Finset.mem_filter.mpr ⟨hnA, ?_, ?_⟩
      · rw [← hlogn]
        exact Nat.pow_log_le_self 2 hn0
      · rw [← hlogn]
        exact Nat.lt_pow_succ_log_self (by norm_num) n
    have hterm_le : ∀ n ∈ S.filter (fun n => Nat.log 2 n = j),
        (n : ℝ)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
      intro n hn
      have hmem := hsub hn
      have hle : (2 : ℝ) ^ j ≤ (n : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hmem).2.1
      exact inv_anti₀ (by positivity) hle
    calc ∑ n ∈ S.filter (fun n => Nat.log 2 n = j), (n : ℝ)⁻¹
        ≤ ∑ _n ∈ S.filter (fun n => Nat.log 2 n = j), ((2 : ℝ) ^ j)⁻¹ :=
          Finset.sum_le_sum hterm_le
      _ = ((S.filter (fun n => Nat.log 2 n = j)).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ ≤ (C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (1 + d)) * ((2 : ℝ) ^ j)⁻¹ := by
          gcongr
          exact hA j
      _ = C * ((j : ℝ) + 1) ^ (-(1 + d)) := by
          rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
          have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [h2]
  have hsum1 : ∑ n ∈ S, (n : ℝ)⁻¹ ≤ C * ∑ j ∈ J, ((j : ℝ) + 1) ^ (-(1 + d)) := by
    rw [hsum_eq, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj => hfiber_le j hj)
  by_cases hJ : J.Nonempty
  · obtain ⟨J0, hJ0_mem, hJ0_min⟩ := Finset.exists_min_image J id hJ
    obtain ⟨n0, hn0S, hn0j⟩ := Finset.mem_image.mp hJ0_mem
    have hJ0_ge1 : 1 ≤ J0 := by rw [← hn0j]; exact (hS_j n0 hn0S).1
    have hJ0_t : t / 2 ≤ (J0 : ℝ) := by rw [← hn0j]; exact (hS_j n0 hn0S).2
    let M := J.sup id
    have hJ_sub : J ⊆ Finset.Ico J0 (M + 1) := by
      intro j hj
      refine Finset.mem_Ico.mpr ⟨hJ0_min j hj, ?_⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
    have hstep_mvt : ∀ j : ℕ, 1 ≤ j →
        d * ((j : ℝ) + 1) ^ (-(1 + d)) ≤ (j : ℝ) ^ (-d) - ((j : ℝ) + 1) ^ (-d) := by
      intro j hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hderiv : ∀ x ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1),
          HasDerivAt (fun u : ℝ => u ^ (-d)) (-d * x ^ (-d - 1)) x := by
        intro x hx
        have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hj_pos hx.1)
        simpa [mul_comm] using (Real.hasDerivAt_rpow_const (Or.inl hx_ne) (p := -d))
      have hcont : ContinuousOn (fun u : ℝ => u ^ (-d)) (Set.Icc (j : ℝ) ((j : ℝ) + 1)) :=
        fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1),
          HasDerivWithinAt (fun u : ℝ => u ^ (-d)) (-d * x ^ (-d - 1)) (Set.Ioo (j : ℝ) ((j : ℝ) + 1)) x :=
        fun x hx => (hderiv x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (-d))
        (fun u : ℝ => -d * u ^ (-d - 1)) (by linarith : (j : ℝ) < (j : ℝ) + 1) hcont
        (fun x hx => hderiv x (Set.Ioo_subset_Icc_self hx))
      have hslope' : ((j : ℝ) + 1) ^ (-d) - (j : ℝ) ^ (-d) = -d * c ^ (-d - 1) := by
        have hden : ((j : ℝ) + 1) - (j : ℝ) = 1 := by ring
        rw [hden, div_one] at hslope
        exact hslope.symm
      have hc_pos : 0 < c := lt_trans hj_pos hc.1
      have hpow_le : ((j : ℝ) + 1) ^ (-(1 + d)) ≤ c ^ (-d - 1) := by
        have heq : -(1 + d) = -d - 1 := by ring
        rw [← heq, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (le_of_lt hc_pos) (le_of_lt hc.2) (by positivity))
      nlinarith
    have hsum_nonneg : ∀ j ∈ Finset.Ico J0 (M + 1) \ J, (0 : ℝ) ≤ ((j : ℝ) + 1) ^ (-(1 + d)) := by
      intro j _
      positivity
    have hsum_J_le : ∑ j ∈ J, ((j : ℝ) + 1) ^ (-(1 + d)) ≤
        ∑ j ∈ Finset.Ico J0 (M + 1), ((j : ℝ) + 1) ^ (-(1 + d)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hJ_sub (fun j _ _ => by positivity)
    have hd_sum_le : d * ∑ j ∈ Finset.Ico J0 (M + 1), ((j : ℝ) + 1) ^ (-(1 + d)) ≤
        (J0 : ℝ) ^ (-d) := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.Ico J0 (M + 1), d * ((j : ℝ) + 1) ^ (-(1 + d))
          ≤ ∑ j ∈ Finset.Ico J0 (M + 1), ((j : ℝ) ^ (-d) - ((j : ℝ) + 1) ^ (-d)) := by
            apply Finset.sum_le_sum
            intro j hj
            exact hstep_mvt j (le_trans hJ0_ge1 (Finset.mem_Ico.mp hj).1)
        _ ≤ (J0 : ℝ) ^ (-d) := by
            by_cases hJM : J0 ≤ M + 1
            · rw [Finset.sum_Ico_eq_sum_range]
              have htele : ∀ k : ℕ,
                  ∑ x ∈ Finset.range k, (((J0 + x : ℕ) : ℝ) ^ (-d) - (((J0 + x : ℕ) : ℝ) + 1) ^ (-d)) =
                    (J0 : ℝ) ^ (-d) - ((J0 + k : ℕ) : ℝ) ^ (-d) := by
                intro k
                induction k with
                | zero => simp
                | succ k ih =>
                  rw [Finset.sum_range_succ, ih]
                  push_cast
                  ring
              rw [htele (M + 1 - J0)]
              have : 0 ≤ ((J0 + (M + 1 - J0) : ℕ) : ℝ) ^ (-d) := by positivity
              linarith
            · have : Finset.Ico J0 (M + 1) = ∅ := Finset.Ico_eq_empty (by omega)
              rw [this, Finset.sum_empty]
              positivity
    have hJ0_pow : (J0 : ℝ) ^ (-d) ≤ (t / 2) ^ (-d) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by linarith)]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by linarith) hJ0_t (le_of_lt hd))
    have hJ_final : ∑ j ∈ J, ((j : ℝ) + 1) ^ (-(1 + d)) ≤ (2 : ℝ) ^ d / d * t ^ (-d) := by
      have h1 : d * ∑ j ∈ J, ((j : ℝ) + 1) ^ (-(1 + d)) ≤ (t / 2) ^ (-d) := by
        calc d * ∑ j ∈ J, ((j : ℝ) + 1) ^ (-(1 + d))
            ≤ d * ∑ j ∈ Finset.Ico J0 (M + 1), ((j : ℝ) + 1) ^ (-(1 + d)) := by gcongr
          _ ≤ (J0 : ℝ) ^ (-d) := hd_sum_le
          _ ≤ (t / 2) ^ (-d) := hJ0_pow
      have ht2_eq : (t / 2) ^ (-d) = (2 : ℝ) ^ d * t ^ (-d) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith),
            Real.div_rpow (by linarith) (by positivity), inv_div, div_eq_mul_inv, mul_comm]
      rw [ht2_eq] at h1
      calc ∑ j ∈ J, ((j : ℝ) + 1) ^ (-(1 + d))
          ≤ ((2 : ℝ) ^ d * t ^ (-d)) / d := (le_div_iff₀ hd).mpr (by linarith)
        _ = (2 : ℝ) ^ d / d * t ^ (-d) := by ring
    calc ∑ n ∈ S, (n : ℝ)⁻¹
        ≤ C * ∑ j ∈ J, ((j : ℝ) + 1) ^ (-(1 + d)) := hsum1
      _ ≤ C * ((2 : ℝ) ^ d / d * t ^ (-d)) := by gcongr
      _ = C * (2 : ℝ) ^ d / d / t ^ d := by
          rw [Real.rpow_neg (by linarith), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
          ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have : Nat.log 2 n ∈ J := Finset.mem_image_of_mem _ hn
      rw [hJ] at this
      simp at this
    rw [hS_empty, Finset.sum_empty]
    positivity
