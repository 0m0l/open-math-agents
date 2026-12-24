import OMAStatements.S_mo_252768

open OMA.S_mo_252768

theorem OMA.solution : type_of% @OMA.S_mo_252768.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd0 hd2 x y
    constructor
    · rintro ⟨h1, h2, hy⟩
      have hx : x = d / 2 := by
        have h3 : d * (d - 2 * x) = 0 := by nlinarith
        rcases mul_eq_zero.mp h3 with h | h
        · linarith
        · linarith
      refine ⟨hx, ?_⟩
      have hy2 : y ^ 2 = 1 - d ^ 2 / 4 := by subst hx; nlinarith
      unfold height
      rw [← hy2, Real.sqrt_sq hy]
    · rintro ⟨hx, hy⟩
      have hnn : 0 ≤ 1 - d ^ 2 / 4 := by nlinarith
      have hy2 : y ^ 2 = 1 - d ^ 2 / 4 := by
        rw [hy]; unfold height; exact Real.sq_sqrt hnn
      refine ⟨?_, ?_, ?_⟩
      · subst hx; nlinarith
      · subst hx; nlinarith
      · rw [hy]; exact Real.sqrt_nonneg _
  · intro d hd0 hd2
    have hm : 0 < 1 - ((2 + d) / 2) ^ 2 / 4 := by nlinarith
    have hsm : 0 < Real.sqrt (1 - ((2 + d) / 2) ^ 2 / 4) := Real.sqrt_pos.mpr hm
    refine ⟨(2 - d) / 2, 1 / Real.sqrt (1 - ((2 + d) / 2) ^ 2 / 4), by linarith,
      by positivity, ?_⟩
    intro a b ha0 ha2 hb0 hb2 hra hrb
    have ha : a < (2 + d) / 2 := by
      have := (abs_lt.mp hra).2; linarith
    have hb : b < (2 + d) / 2 := by
      have := (abs_lt.mp hrb).2; linarith
    have hu : 1 - ((2 + d) / 2) ^ 2 / 4 ≤ 1 - a ^ 2 / 4 := by nlinarith
    have hv : 1 - ((2 + d) / 2) ^ 2 / 4 ≤ 1 - b ^ 2 / 4 := by nlinarith
    have hu0 : 0 ≤ 1 - a ^ 2 / 4 := by linarith
    have hv0 : 0 ≤ 1 - b ^ 2 / 4 := by linarith
    have hsu := Real.sqrt_le_sqrt hu
    have hsv0 := Real.sqrt_nonneg (1 - b ^ 2 / 4)
    have key : (Real.sqrt (1 - a ^ 2 / 4) - Real.sqrt (1 - b ^ 2 / 4)) *
        (Real.sqrt (1 - a ^ 2 / 4) + Real.sqrt (1 - b ^ 2 / 4)) =
        (b - a) * ((a + b) / 4) := by
      have e1 := Real.sq_sqrt hu0
      have e2 := Real.sq_sqrt hv0
      nlinarith
    have hab : |(a + b) / 4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    unfold height
    rw [show 1 / Real.sqrt (1 - ((2 + d) / 2) ^ 2 / 4) * |a - b| =
        |a - b| / Real.sqrt (1 - ((2 + d) / 2) ^ 2 / 4) by ring, le_div_iff₀ hsm]
    calc |Real.sqrt (1 - a ^ 2 / 4) - Real.sqrt (1 - b ^ 2 / 4)| *
          Real.sqrt (1 - ((2 + d) / 2) ^ 2 / 4)
        ≤ |Real.sqrt (1 - a ^ 2 / 4) - Real.sqrt (1 - b ^ 2 / 4)| *
          (Real.sqrt (1 - a ^ 2 / 4) + Real.sqrt (1 - b ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |(Real.sqrt (1 - a ^ 2 / 4) - Real.sqrt (1 - b ^ 2 / 4)) *
          (Real.sqrt (1 - a ^ 2 / 4) + Real.sqrt (1 - b ^ 2 / 4))| := by
          rw [abs_mul, abs_of_nonneg (by positivity :
            0 ≤ Real.sqrt (1 - a ^ 2 / 4) + Real.sqrt (1 - b ^ 2 / 4))]
      _ = |b - a| * |(a + b) / 4| := by rw [key, abs_mul]
      _ ≤ |b - a| * 1 := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
      _ = |a - b| := by rw [mul_one, abs_sub_comm]
  · intro r C hr hC
    have ht0 : 0 < min (min (r / 2) 1) (1 / (2 * (C ^ 2 + 1))) :=
      lt_min (lt_min (by linarith) one_pos) (by positivity)
    have ht1 : min (min (r / 2) 1) (1 / (2 * (C ^ 2 + 1))) ≤ 1 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have htr : min (min (r / 2) 1) (1 / (2 * (C ^ 2 + 1))) ≤ r / 2 :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have htc : min (min (r / 2) 1) (1 / (2 * (C ^ 2 + 1))) ≤ 1 / (2 * (C ^ 2 + 1)) :=
      min_le_right _ _
    generalize min (min (r / 2) 1) (1 / (2 * (C ^ 2 + 1))) = t at ht0 ht1 htr htc
    have hct : t * (2 * (C ^ 2 + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp htc
    have h2 : height 2 = 0 := by unfold height; norm_num
    refine ⟨2 - t, by linarith, by linarith, ?_, ?_⟩
    · rw [show 2 - t - 2 = -t by ring, abs_neg, abs_of_pos ht0]; linarith
    · rw [h2, sub_zero, show 2 - t - 2 = -t by ring, abs_neg, abs_of_pos ht0]
      unfold height
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.lt_sqrt (by positivity)]
      have hq : t * (C ^ 2 * t) ≤ t * (1 / 2) := by
        apply mul_le_mul_of_nonneg_left _ ht0.le
        nlinarith
      nlinarith
  · intro f g A B hAB hf hg x y
    calc |g (f x) - g (f y)| ≤ B * |f x - f y| := hg _ _
      _ ≤ B * (A * |x - y|) := mul_le_mul_of_nonneg_left (hf x y) hAB.2
      _ = (B * A) * |x - y| := by ring
