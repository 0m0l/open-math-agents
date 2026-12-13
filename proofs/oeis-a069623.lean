import OMAStatements.S_oeis_a069623

open Filter Asymptotics OMA.S_oeis_a069623

private lemma pow6_le (k : ℕ) : k ^ 6 ≤ 1038 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k < 9
    · interval_cases k <;> decide
    · have hk : 9 ≤ k := by omega
      have hstep : (k + 1) ^ 6 ≤ 2 * k ^ 6 := by
        have h1 : (k + 1) * 9 ≤ 10 * k := by omega
        have h2 : ((k + 1) * 9) ^ 6 ≤ (10 * k) ^ 6 := Nat.pow_le_pow_left h1 6
        have h3 : (10 * k) ^ 6 ≤ (2 * k ^ 6) * 9 ^ 6 := by
          calc (10 * k) ^ 6 = 10 ^ 6 * k ^ 6 := by ring
            _ ≤ (2 * 9 ^ 6) * k ^ 6 := Nat.mul_le_mul_right _ (by decide)
            _ = (2 * k ^ 6) * 9 ^ 6 := by ring
        rw [mul_pow] at h2
        exact Nat.le_of_mul_le_mul_right (le_trans h2 h3) (by decide)
      calc (k + 1) ^ 6 ≤ 2 * k ^ 6 := hstep
        _ ≤ 2 * (1038 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 1038 * 2 ^ (k + 1) := by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a069623.main := by
  classical
  refine IsBigO.of_bound 7 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let S := (Finset.Icc 1 n).filter (fun c => c ^ 3 ≤ n)
  let L := Nat.log 2 n
  have hsub : (Finset.Icc 1 n).filter IsPerfectPower ⊆
      (Finset.range (Nat.sqrt n + 1)).image (· ^ 2) ∪
      (S ×ˢ Finset.range (L + 1)).image (fun p => p.1 ^ p.2) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨h1, hmn⟩, b, k, hk, rfl⟩ := hm
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b ^ t, ?_, by rw [← pow_mul]; ring_nf⟩)
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_sqrt, ← pow_add]
      exact hmn
    · rcases lt_or_ge b 2 with hb | hb
      · interval_cases b
        · simp at h1
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨1, ?_, by simp⟩)
          have : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
          rw [Finset.mem_range]; omega
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b, 2 * t + 1), ?_, rfl⟩)
        have hb3 : b ^ 3 ≤ n := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmn
        have hbn : b ≤ n := le_trans (Nat.le_self_pow (by omega) b) hmn
        have h2k : 2 ^ (2 * t + 1) ≤ n := le_trans (Nat.pow_le_pow_left hb _) hmn
        simp only [Finset.mem_product, S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range,
          Nat.lt_succ_iff]
        exact ⟨⟨⟨by omega, hbn⟩, hb3⟩, Nat.le_log_of_pow_le (by decide) h2k⟩
  have ha : a n ≤ (Nat.sqrt n + 1) + S.card * (L + 1) := by
    calc a n ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = _ := by rw [Finset.card_range, Finset.card_product, Finset.card_range]
  have hS3 : S.card ^ 3 ≤ n := by
    by_contra h
    push Not at h
    have hsubS : S ⊆ Finset.Ico 1 S.card := by
      intro c hc
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hc
      rw [Finset.mem_Ico]
      exact ⟨hc.1.1, by by_contra hge; push Not at hge; exact absurd (le_trans (Nat.pow_le_pow_left hge 3) hc.2) (not_le_of_gt h)⟩
    have := Finset.card_le_card hsubS
    rw [Nat.card_Ico] at this
    have : 0 < S.card := by by_contra h0; simp_all
    omega
  have hS2 : S.card ^ 2 ≤ n := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · simp [h0]
    · exact le_trans (Nat.pow_le_pow_right hpos (by decide : 2 ≤ 3)) hS3
  have hSL : (S.card * L) ^ 2 ≤ 11 * n := by
    have hL6 : L ^ 6 ≤ 1038 * n := le_trans (pow6_le L) (Nat.mul_le_mul_left 1038 (Nat.pow_log_le_self 2 (by omega)))
    have h6 : ((S.card * L) ^ 2) ^ 3 ≤ (11 * n) ^ 3 := by
      calc ((S.card * L) ^ 2) ^ 3 = (S.card ^ 3) ^ 2 * L ^ 6 := by ring
        _ ≤ n ^ 2 * (1038 * n) := Nat.mul_le_mul (Nat.pow_le_pow_left hS3 2) hL6
        _ ≤ (11 * n) ^ 3 := by nlinarith
    exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp h6
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsq : ((Nat.sqrt n : ℕ) : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have hS_r : (S.card : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast hS2
  have hSL_r : (S.card : ℝ) * (L : ℝ) ≤ 4 * Real.sqrt n := by
    have hnn : (0 : ℝ) ≤ 4 * Real.sqrt n := by positivity
    have hsq2 : ((S.card : ℝ) * (L : ℝ)) ^ 2 ≤ 11 * (n : ℝ) := by exact_mod_cast hSL
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have ha_r : (a n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 + (S.card : ℝ) * (L : ℝ) + (S.card : ℝ) := by
    have : (a n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 + (S.card : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast ha
    linarith
  linarith
