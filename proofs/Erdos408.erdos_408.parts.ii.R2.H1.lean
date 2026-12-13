import OMAReductions.R_Erdos408_erdos_408_parts_ii_R2

/-! Proof of H1. -/

open Filter

private lemma totient_iter_one_of_le {n k₁ k₂ : ℕ} (h1 : Nat.totient^[k₁] n = 1) (hle : k₁ ≤ k₂) :
    Nat.totient^[k₂] n = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, Function.iterate_add_apply, h1]
  exact Function.iterate_fixed Nat.totient_one d

private lemma totient_iter_exists : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ Nat.totient^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · exact ⟨1, le_rfl, by simp [hn1]⟩
    have hn2 : 2 ≤ n := by omega
    have hlt : Nat.totient n < n := Nat.totient_lt n (by omega)
    have hpos : 1 ≤ Nat.totient n := Nat.totient_pos.mpr (by omega)
    obtain ⟨k, hk1, hk⟩ := ih (Nat.totient n) hlt hpos
    refine ⟨k + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply, hk]

private lemma f_le_of_totient_iter_one {n k : ℕ} (hk : 1 ≤ k) (h1 : Nat.totient^[k] n = 1) :
    Erdos408.f n ≤ k :=
  Nat.sInf_le ⟨hk, h1⟩

private lemma lt_f_of_two_le_totient_iter {n k : ℕ} (hn : 1 ≤ n) (h2 : 2 ≤ Nat.totient^[k] n) :
    k < Erdos408.f n := by
  by_contra hle
  have hle' : Erdos408.f n ≤ k := by omega
  have hmem := Nat.sInf_mem (totient_iter_exists n hn)
  have h1 := totient_iter_one_of_le hmem.2 hle'
  omega

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_ii_R2.H1 := by
  rintro ⟨β, hβ0, hH2⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨β / Real.log 2, fun ε hε => ?_⟩
  obtain ⟨q, hq⟩ := exists_nat_gt (max (4 / (ε * Real.log 2)) 1)
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq
    have h1q : 1 < q := by exact_mod_cast this
    omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h2q : 2 / ((q : ℝ) * Real.log 2) < ε / 2 := by
    have h1 : 4 / (ε * Real.log 2) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq
    have h2 : 4 < (q : ℝ) * (ε * Real.log 2) := (div_lt_iff₀ (mul_pos hε hlog2)).mp h1
    rw [div_lt_div_iff₀ (mul_pos hq_pos hlog2) (by norm_num : (0 : ℝ) < 2)]
    linarith
  let p₁ : ℤ := ⌊β * (q : ℝ)⌋ - 1
  let p₂ : ℕ := ⌊β * (q : ℝ)⌋₊ + 1
  have hp₁_lt : (p₁ : ℝ) < β * (q : ℝ) := by
    have hfl : (⌊β * (q : ℝ)⌋ : ℝ) ≤ β * (q : ℝ) := Int.floor_le _
    simp only [p₁, Int.cast_sub, Int.cast_one]
    linarith
  have hp₂_gt : β * (q : ℝ) < (p₂ : ℝ) := by
    simp only [p₂, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hp₂_le : (p₂ : ℝ) ≤ β * (q : ℝ) + 1 := by
    simp only [p₂, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (mul_nonneg hβ0 (le_of_lt hq_pos))]
  have hp₁_ge : β * (q : ℝ) - 2 < (p₁ : ℝ) := by
    have hfl := Int.lt_floor_add_one (β * (q : ℝ))
    simp only [p₁, Int.cast_sub, Int.cast_one]
    linarith
  have hp₂_1 : 1 ≤ p₂ := by omega
  obtain ⟨Klog, hKlog⟩ := exists_nat_gt (4 * (β + 2) / ε + 2)
  let N₁ : ℕ := max (2 ^ q) (max 3 (2 ^ Klog))
  have himp : ∀ n : ℕ, N₁ ≤ n →
      Nat.totient^[p₂ * Nat.log 2 n / q] n = 1 ∧
      (0 < p₁ → 2 ≤ Nat.totient^[p₁.toNat * Nat.log 2 n / q] n) →
      |(Erdos408.f n : ℝ) / Real.log n - β / Real.log 2| < ε := by
    intro n hn ⟨hhi, hlo⟩
    have hn_2q : 2 ^ q ≤ n := le_trans (le_max_left _ _) hn
    have hn3 : 3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn_2K : 2 ^ Klog ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hL_ge_q : q ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hn_2q
    have hL_ge_K : Klog ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hn_2K
    have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpow_lo : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hpow_hi : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    have hL_log_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n)) hpow_lo
      rwa [Real.log_pow] at h1
    have hlog_lt_L1 : Real.log n < ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
      have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hpow_hi
      rw [Real.log_pow] at h1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have hk2_pos : 1 ≤ p₂ * Nat.log 2 n / q := by
      have : q * 1 ≤ p₂ * Nat.log 2 n := by nlinarith
      exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)
    have hf_le : Erdos408.f n ≤ p₂ * Nat.log 2 n / q := f_le_of_totient_iter_one hk2_pos hhi
    have hf_le_r : (Erdos408.f n : ℝ) ≤ (p₂ : ℝ) * (Nat.log 2 n : ℝ) / (q : ℝ) := by
      have h1 : (Erdos408.f n : ℝ) ≤ ((p₂ * Nat.log 2 n / q : ℕ) : ℝ) := by exact_mod_cast hf_le
      have h2 : ((p₂ * Nat.log 2 n / q : ℕ) : ℝ) * (q : ℝ) ≤ ((p₂ * Nat.log 2 n : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (p₂ * Nat.log 2 n) q
      rw [le_div_iff₀ hq_pos]
      simpa [Nat.cast_mul] using le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt hq_pos)) h2
    have hL_le : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := (le_div_iff₀ hlog2).mpr hL_log_le
    have hupper : (Erdos408.f n : ℝ) / Real.log n < β / Real.log 2 + ε := by
      have h1 : (Erdos408.f n : ℝ) ≤ (β * (q : ℝ) + 1) * (Real.log n / Real.log 2) / (q : ℝ) := by
        have hp2_mul : (p₂ : ℝ) * (Nat.log 2 n : ℝ) ≤ (β * (q : ℝ) + 1) * (Real.log n / Real.log 2) :=
          mul_le_mul hp₂_le hL_le (Nat.cast_nonneg _) (by positivity)
        exact le_trans hf_le_r (div_le_div_of_nonneg_right hp2_mul (le_of_lt hq_pos))
      have h2 : (Erdos408.f n : ℝ) / Real.log n ≤ β / Real.log 2 + 1 / ((q : ℝ) * Real.log 2) := by
        rw [div_le_iff₀ hlogn_pos]
        have hrew : (β / Real.log 2 + 1 / ((q : ℝ) * Real.log 2)) * Real.log n =
            (β * (q : ℝ) + 1) * (Real.log n / Real.log 2) / (q : ℝ) := by
          field_simp
        linarith
      have h3 : 1 / ((q : ℝ) * Real.log 2) < ε := by
        have : 1 / ((q : ℝ) * Real.log 2) < 2 / ((q : ℝ) * Real.log 2) := by
          apply div_lt_div_of_pos_right (by norm_num) (mul_pos hq_pos hlog2)
        linarith
      linarith
    have hlower : β / Real.log 2 - ε < (Erdos408.f n : ℝ) / Real.log n := by
      by_cases hp1_pos : 0 < p₁
      · have h2le := hlo hp1_pos
        have hlt_f : p₁.toNat * Nat.log 2 n / q < Erdos408.f n :=
          lt_f_of_two_le_totient_iter (by omega) h2le
        have hf_ge_nat : p₁.toNat * Nat.log 2 n / q + 1 ≤ Erdos408.f n := hlt_f
        have hdiv_lt : (p₁.toNat * Nat.log 2 n : ℝ) < ((p₁.toNat * Nat.log 2 n / q + 1 : ℕ) : ℝ) * (q : ℝ) := by
          have : p₁.toNat * Nat.log 2 n < (p₁.toNat * Nat.log 2 n / q + 1) * q := by
            have := Nat.div_add_mod (p₁.toNat * Nat.log 2 n) q
            have := Nat.mod_lt (p₁.toNat * Nat.log 2 n) (by omega : 0 < q)
            nlinarith
          exact_mod_cast this
        have hp1_eq : (p₁.toNat : ℝ) = (p₁ : ℝ) := by
          have : (p₁.toNat : ℤ) = p₁ := Int.toNat_of_nonneg (le_of_lt hp1_pos)
          exact_mod_cast this
        have hf_gt : (p₁ : ℝ) * (Nat.log 2 n : ℝ) / (q : ℝ) < (Erdos408.f n : ℝ) := by
          rw [div_lt_iff₀ hq_pos, ← hp1_eq]
          have h1 : ((p₁.toNat * Nat.log 2 n / q + 1 : ℕ) : ℝ) ≤ (Erdos408.f n : ℝ) := by
            exact_mod_cast hf_ge_nat
          exact lt_of_lt_of_le (by simpa [Nat.cast_mul] using hdiv_lt)
            (mul_le_mul_of_nonneg_right h1 (le_of_lt hq_pos))
        have hL_gt : Real.log n / Real.log 2 - 1 < (Nat.log 2 n : ℝ) := by
          have := (div_lt_iff₀ hlog2).mpr hlog_lt_L1
          linarith
        have hp1_rpos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pos
        have h1 : (p₁ : ℝ) * (Real.log n / Real.log 2 - 1) / (q : ℝ) < (Erdos408.f n : ℝ) := by
          refine lt_trans ?_ hf_gt
          exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hL_gt hp1_rpos) hq_pos
        have h2 : (p₁ : ℝ) / ((q : ℝ) * Real.log 2) - (p₁ : ℝ) / ((q : ℝ) * Real.log n) <
            (Erdos408.f n : ℝ) / Real.log n := by
          rw [lt_div_iff₀ hlogn_pos]
          have hrew : ((p₁ : ℝ) / ((q : ℝ) * Real.log 2) - (p₁ : ℝ) / ((q : ℝ) * Real.log n)) * Real.log n =
              (p₁ : ℝ) * (Real.log n / Real.log 2 - 1) / (q : ℝ) := by
            field_simp
          linarith
        have hp1_div_ge : β / Real.log 2 - 2 / ((q : ℝ) * Real.log 2) < (p₁ : ℝ) / ((q : ℝ) * Real.log 2) := by
          have hrew : β / Real.log 2 - 2 / ((q : ℝ) * Real.log 2) =
              (β * (q : ℝ) - 2) / ((q : ℝ) * Real.log 2) := by field_simp
          rw [hrew]
          exact div_lt_div_of_pos_right hp₁_ge (mul_pos hq_pos hlog2)
        have hp1_div_le : (p₁ : ℝ) / (q : ℝ) < β := (div_lt_iff₀ hq_pos).mpr hp₁_lt
        have hlogn_big : 2 * (β + 2) / ε < Real.log n := by
          have hK_r : 4 * (β + 2) / ε + 2 < (Klog : ℝ) := hKlog
          have hKL : (Klog : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hL_ge_K
          have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
            have := Real.log_two_gt_d9
            linarith
          have hK_pos : (0 : ℝ) < (Klog : ℝ) := by
            have : (0 : ℝ) < 4 * (β + 2) / ε + 2 := by positivity
            linarith
          have hL_ge : (Nat.log 2 n : ℝ) * (1 / 2 : ℝ) < Real.log n := by
            have := mul_lt_mul_of_pos_left hlog2_gt (lt_of_lt_of_le hK_pos hKL)
            linarith
          have hhalf : 2 * (β + 2) / ε = (4 * (β + 2) / ε) * (1 / 2 : ℝ) := by ring
          linarith
        have herr : (p₁ : ℝ) / ((q : ℝ) * Real.log n) < ε / 2 := by
          have hrew : (p₁ : ℝ) / ((q : ℝ) * Real.log n) = ((p₁ : ℝ) / (q : ℝ)) / Real.log n := by field_simp
          rw [hrew, div_lt_iff₀ hlogn_pos]
          have : 2 * (β + 2) < Real.log n * ε := (div_lt_iff₀ hε).mp hlogn_big
          nlinarith
        linarith
      · have hp1_le : (p₁ : ℝ) ≤ 0 := by exact_mod_cast (show p₁ ≤ 0 by omega)
        have hβ_small : β / Real.log 2 < ε / 2 := by
          have hβq : β * (q : ℝ) < 2 := by linarith
          have : β / Real.log 2 < 2 / ((q : ℝ) * Real.log 2) := by
            rw [div_lt_div_iff₀ hlog2 (mul_pos hq_pos hlog2)]
            nlinarith
          linarith
        have hnn : 0 ≤ (Erdos408.f n : ℝ) / Real.log n := div_nonneg (Nat.cast_nonneg _) (le_of_lt hlogn_pos)
        linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 / δ) 2)
  have hm1 : 1 ≤ m := by
    have : (2 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
    have : 2 < m := by exact_mod_cast this
    omega
  obtain ⟨N₀, hN₀⟩ := hH2 p₁ p₂ q hq1 hp₁_lt hp₂_gt m hm1
  refine ⟨max N₀ (m * N₁ + 1), fun N hN => ?_⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNmN1 : m * N₁ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hpd_le1 := Set.partialDensity_le_one {n : ℕ | |(Erdos408.f n : ℝ) / Real.log n - β / Real.log 2| < ε} Set.univ N
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  have hcard_H2 := hN₀ N hNN₀
  classical
  let A := (Finset.range N).filter (fun n =>
    Nat.totient^[p₂ * Nat.log 2 n / q] n = 1 ∧
    (0 < p₁ → 2 ≤ Nat.totient^[p₁.toNat * Nat.log 2 n / q] n))
  let B := (Finset.range N).filter (fun n => |(Erdos408.f n : ℝ) / Real.log n - β / Real.log 2| < ε)
  have hsub : A \ Finset.range N₁ ⊆ B := by
    intro n hn
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, A, B] at hn ⊢
    exact ⟨hn.1.1, himp n (by omega) hn.1.2⟩
  have hcard_le : A.card ≤ B.card + N₁ := by
    have h1 : (A \ Finset.range N₁).card ≤ B.card := Finset.card_le_card hsub
    have h2 : A.card ≤ (A \ Finset.range N₁).card + (Finset.range N₁).card := by
      have := Finset.card_sdiff_add_card_inter A (Finset.range N₁)
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := Finset.range N₁))
      omega
    rw [Finset.card_range] at h2
    omega
  have hpd_eq : ({n : ℕ | |(Erdos408.f n : ℝ) / Real.log n - β / Real.log 2| < ε}).partialDensity Set.univ N =
      (B.card : ℝ) / (N : ℝ) := by
    unfold Set.partialDensity
    have h1 : (({n : ℕ | |(Erdos408.f n : ℝ) / Real.log n - β / Real.log 2| < ε} ∩ Set.univ) ∩ Set.Iio N) =
        (B : Set ℕ) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_Iio, Set.mem_ofPred_eq,
        Finset.mem_coe, Finset.mem_filter, Finset.mem_range, B]
      exact and_comm
    have h2 : (Set.univ ∩ Set.Iio N : Set ℕ) = ((Finset.range N : Finset ℕ) : Set ℕ) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_Iio, Finset.mem_coe, Finset.mem_range]
    rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
  rw [hpd_eq]
  have hnat_bound : (m - 1) * N ≤ m * B.card + m * N₁ := by
    have h1 := Nat.mul_le_mul_left m hcard_le
    rw [Nat.mul_add] at h1
    exact le_trans hcard_H2 h1
  set b : ℕ := B.card
  have hreal_bound : ((m : ℝ) - 1) * (N : ℝ) ≤ (m : ℝ) * (b : ℝ) + (m : ℝ) * (N₁ : ℝ) := by
    have hcast : (((m - 1) * N : ℕ) : ℝ) ≤ ((m * b + m * N₁ : ℕ) : ℝ) := by
      exact_mod_cast hnat_bound
    rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hcast
    exact hcast
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hN1_le : (m : ℝ) * (N₁ : ℝ) ≤ (N : ℝ) := by
    have : m * N₁ ≤ N := by omega
    exact_mod_cast this
  have hdiff_le : 1 - (b : ℝ) / (N : ℝ) ≤ 2 / (m : ℝ) := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    have hrew : 1 - 2 / (m : ℝ) = ((m : ℝ) - 2) / (m : ℝ) := by
      rw [sub_div, div_self hm_pos.ne']
    rw [hrew, div_le_div_iff₀ hm_pos hN_rpos]
    have h1 : ((m : ℝ) - 2) * (N : ℝ) = ((m : ℝ) - 1) * (N : ℝ) - (N : ℝ) := by ring
    linarith only [h1, hreal_bound, hN1_le]
  have h2m_lt : 2 / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : 2 / δ < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    have h2 := (div_lt_iff₀ hδ).mp h1
    linarith only [h2]
  linarith only [hdiff_le, h2m_lt]
