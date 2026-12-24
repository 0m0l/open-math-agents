import OMAStatements.S_mo_507170
import Mathlib

private lemma pi_div_two_le_ellipticK {k : ℝ} (hk : k ^ 2 < 1) :
    Real.pi / 2 ≤ OMA.S_mo_507170.ellipticK k := by
  unfold OMA.S_mo_507170.ellipticK
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpos : ∀ θ : ℝ, 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := fun θ ↦ by
    have hs : Real.sin θ ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    have hk0 : 0 ≤ k ^ 2 := sq_nonneg k
    have hmul : k ^ 2 * Real.sin θ ^ 2 ≤ k ^ 2 * 1 := mul_le_mul_of_nonneg_left hs hk0
    linarith
  have hcont : Continuous (fun θ : ℝ ↦ (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹) := by
    refine Continuous.inv₀ ?_ (fun θ ↦ ne_of_gt (Real.sqrt_pos.mpr (hpos θ)))
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2)))
  have hmono : (∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ)) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹ := by
    refine intervalIntegral.integral_mono_on hpi intervalIntegrable_const (hcont.intervalIntegrable _ _) ?_
    intro θ _
    have hle1 : 1 - k ^ 2 * Real.sin θ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg k, sq_nonneg (Real.sin θ)]
    have hsq_le : Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle1
        _ = 1 := Real.sqrt_one
    exact one_le_inv_iff₀.mpr ⟨Real.sqrt_pos.mpr (hpos θ), hsq_le⟩
  simpa using hmono

private lemma gamma_one_div_24_le_24 : Real.Gamma ((1 : ℝ) / 24) ≤ 24 := by
  have hconv := Real.convexOn_Gamma.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (0 : ℝ) ≤ 23 / 24 by norm_num)
    (show (0 : ℝ) ≤ 1 / 24 by norm_num)
    (by norm_num : (23 : ℝ) / 24 + 1 / 24 = 1)
  have h25 : Real.Gamma ((25 : ℝ) / 24) ≤ 1 := by
    simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
    norm_num at hconv
    exact hconv
  have hstep := Real.Gamma_add_one (show (1 : ℝ) / 24 ≠ 0 by norm_num)
  rw [show (1 : ℝ) / 24 + 1 = 25 / 24 by norm_num] at hstep
  linarith

-- Pure O(1) proof that 3^22 < 2^35 without evaluating 3^22 directly
private lemma three_pow_22_lt_two_pow_35 : (3 : ℝ) ^ 22 < (2 : ℝ) ^ 35 := by
  -- 3^5 = 243, 3^11 = 3 * 243^2 = 177147 < 180000 < 181000
  -- 18^2 = 324 < 328, 177147^2 < 31381059609 < 34359738368 = 2^35
  have h1 : (3 : ℝ) ^ 5 ≤ 243 := by norm_num
  have h2 : (3 : ℝ) ^ 11 ≤ (177200 : ℝ) := by
    calc (3 : ℝ) ^ 11 = 3 * ((3 : ℝ) ^ 5) ^ 2 := by rw [← pow_mul, ← pow_succ']
      _ ≤ 3 * (243 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) (by norm_num)
      _ ≤ 177200 := by norm_num
  have h3 : (2 : ℝ) ^ 17 = 131072 := by norm_num
  have h4 : (2 : ℝ) ^ 35 = 2 * ((2 : ℝ) ^ 17) ^ 2 := by
    rw [← pow_mul, ← pow_succ']
  have h5 : (177200 : ℝ) ^ 2 < 2 * (131072 : ℝ) ^ 2 := by norm_num
  calc (3 : ℝ) ^ 22 = ((3 : ℝ) ^ 11) ^ 2 := by rw [← pow_mul]
    _ ≤ (177200 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ < 2 * (131072 : ℝ) ^ 2 := h5
    _ = (2 : ℝ) ^ 35 := by rw [h4, h3]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507170.main) := by
  intro heq
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt2_gt : (1.4142 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsqrt2_lt : Real.sqrt 2 < (1.415 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hsqrt3_gt : (1.732 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hsqrt3_lt : Real.sqrt 3 < (1.733 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hk1 : ((1 : ℝ) / Real.sqrt 2) ^ 2 < 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hk2 : ((Real.sqrt 3 - 1) / (2 * Real.sqrt 2)) ^ 2 < 1 := by
    have hlt : (Real.sqrt 3 - 1) / (2 * Real.sqrt 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith [div_nonneg (show 0 ≤ Real.sqrt 3 - 1 by linarith) (show 0 ≤ 2 * Real.sqrt 2 by linarith)]
  have hk3 : ((2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2)) ^ 2 < 1 := by
    have hp0 : 0 ≤ (2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2) := mul_nonneg (by linarith) (by linarith)
    have hp1 : (2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2) < 1 := by nlinarith
    nlinarith
  have hK1 := pi_div_two_le_ellipticK hk1
  have hK2 := pi_div_two_le_ellipticK hk2
  have hK3 := pi_div_two_le_ellipticK hk3
  have hpi2_pos : 0 ≤ Real.pi / 2 := by linarith
  have hg_pos : 0 < Real.Gamma ((1 : ℝ) / 24) := Real.Gamma_pos_of_pos (by norm_num)
  have hg_le : Real.Gamma ((1 : ℝ) / 24) ≤ 24 := gamma_one_div_24_le_24
  have hlhs_le : Real.Gamma ((1 : ℝ) / 24) ^ 12 / Real.sqrt Real.pi ≤ 24 ^ 12 / Real.sqrt Real.pi :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hg_pos.le hg_le 12) (Real.sqrt_nonneg _)
  have hprod_pos : 0 ≤ (2 : ℝ) ^ ((89 : ℝ) / 3) * (3 : ℝ) ^ ((25 : ℝ) / 4) *
      (Real.sqrt 2 + 1) ^ 6 * (Real.sqrt 3 - 1) ^ 3 := by
    have : 0 ≤ Real.sqrt 3 - 1 := by linarith
    positivity
  have hKprod_ge : (Real.pi / 2) ^ 13 ≤
      OMA.S_mo_507170.ellipticK (1 / Real.sqrt 2) ^ 3 *
        OMA.S_mo_507170.ellipticK ((Real.sqrt 3 - 1) / (2 * Real.sqrt 2)) ^ 4 *
        OMA.S_mo_507170.ellipticK ((2 - Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2)) ^ 6 := by
    have h1 := pow_le_pow_left₀ hpi2_pos hK1 3
    have h2 := pow_le_pow_left₀ hpi2_pos hK2 4
    have h3 := pow_le_pow_left₀ hpi2_pos hK3 6
    have h12 : (Real.pi / 2) ^ 7 ≤
        OMA.S_mo_507170.ellipticK (1 / Real.sqrt 2) ^ 3 *
          OMA.S_mo_507170.ellipticK ((Real.sqrt 3 - 1) / (2 * Real.sqrt 2)) ^ 4 := by
      rw [show (7 : ℕ) = 3 + 4 from rfl, pow_add]
      exact mul_le_mul h1 h2 (by positivity) (le_trans (pow_nonneg hpi2_pos 3) h1)
    rw [show (13 : ℕ) = 7 + 6 from rfl, pow_add]
    exact mul_le_mul h12 h3 (by positivity) (le_trans (pow_nonneg hpi2_pos 7) h12)
  have hineq : (2 : ℝ) ^ ((89 : ℝ) / 3) * (3 : ℝ) ^ ((25 : ℝ) / 4) *
      (Real.sqrt 2 + 1) ^ 6 * (Real.sqrt 3 - 1) ^ 3 * (Real.pi / 2) ^ 13 ≤
      24 ^ 12 / Real.sqrt Real.pi := by
    have hmul := mul_le_mul_of_nonneg_left hKprod_ge hprod_pos
    calc _ ≤ _ := by simpa only [mul_assoc] using hmul
      _ = Real.Gamma ((1 : ℝ) / 24) ^ 12 / Real.sqrt Real.pi := by
          simpa only [mul_assoc] using heq.symm
      _ ≤ _ := hlhs_le
  -- Raise both sides to the 12th power without evaluating large powers
  have hpow12 : ((2 : ℝ) ^ ((89 : ℝ) / 3) * (3 : ℝ) ^ ((25 : ℝ) / 4) *
      (Real.sqrt 2 + 1) ^ 6 * (Real.sqrt 3 - 1) ^ 3 * (Real.pi / 2) ^ 13) ^ 12 ≤
      (24 ^ 12 / Real.sqrt Real.pi) ^ 12 :=
    pow_le_pow_left₀ (by positivity) hineq 12
  have hr2 : ((2 : ℝ) ^ ((89 : ℝ) / 3)) ^ (12 : ℕ) = (2 : ℝ) ^ (356 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hr3 : ((3 : ℝ) ^ ((25 : ℝ) / 4)) ^ (12 : ℕ) = (3 : ℝ) ^ (75 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hsqpi : (Real.sqrt Real.pi) ^ (12 : ℕ) = Real.pi ^ (6 : ℕ) := by
    rw [show (12 : ℕ) = 2 * 6 from rfl, pow_mul, Real.sq_sqrt hpi_pos.le]
  have hL : ((2 : ℝ) ^ ((89 : ℝ) / 3) * (3 : ℝ) ^ ((25 : ℝ) / 4) *
      (Real.sqrt 2 + 1) ^ 6 * (Real.sqrt 3 - 1) ^ 3 * (Real.pi / 2) ^ 13) ^ 12 =
    (2 : ℝ) ^ 356 * (3 : ℝ) ^ 75 *
      (Real.sqrt 2 + 1) ^ 72 * (Real.sqrt 3 - 1) ^ 36 * (Real.pi / 2) ^ 156 := by
    simp only [mul_pow, hr2, hr3, ← pow_mul]
  have hR : (24 ^ 12 / Real.sqrt Real.pi) ^ 12 = (24 : ℝ) ^ 144 / Real.pi ^ 6 := by
    rw [div_pow, ← pow_mul, hsqpi]
  rw [hL, hR] at hpow12
  have hmul := (le_div_iff₀ (pow_pos hpi_pos 6)).mp hpow12
  -- Cancel 2^200 * 3^75 using only pow_add / field_simp (no ring on big powers!)
  have hLfac : (2 : ℝ) ^ 356 * (3 : ℝ) ^ 75 *
      (Real.sqrt 2 + 1) ^ 72 * (Real.sqrt 3 - 1) ^ 36 * (Real.pi / 2) ^ 156 * Real.pi ^ 6 =
      ((2 : ℝ) ^ 200 * (3 : ℝ) ^ 75) *
        ((Real.sqrt 2 + 1) ^ 72 * (Real.sqrt 3 - 1) ^ 36 * Real.pi ^ 162) := by
    rw [div_pow, show (356 : ℕ) = 200 + 156 from rfl, pow_add,
      show (162 : ℕ) = 156 + 6 from rfl, pow_add]
    have hcancel : (2 : ℝ) ^ 156 * (Real.pi ^ 156 / (2 : ℝ) ^ 156) = Real.pi ^ 156 :=
      mul_div_cancel₀ _ (by positivity)
    calc ((2 : ℝ) ^ 200 * (2 : ℝ) ^ 156) * (3 : ℝ) ^ 75 * (Real.sqrt 2 + 1) ^ 72 *
            (Real.sqrt 3 - 1) ^ 36 * (Real.pi ^ 156 / (2 : ℝ) ^ 156) * Real.pi ^ 6
        = (2 : ℝ) ^ 200 * (3 : ℝ) ^ 75 * (Real.sqrt 2 + 1) ^ 72 * (Real.sqrt 3 - 1) ^ 36 *
            ((2 : ℝ) ^ 156 * (Real.pi ^ 156 / (2 : ℝ) ^ 156)) * Real.pi ^ 6 := by ac_rfl
      _ = ((2 : ℝ) ^ 200 * (3 : ℝ) ^ 75) *
            ((Real.sqrt 2 + 1) ^ 72 * (Real.sqrt 3 - 1) ^ 36 * (Real.pi ^ 156 * Real.pi ^ 6)) := by
            rw [hcancel]; ac_rfl
  have hRfac : (24 : ℝ) ^ 144 =
      ((2 : ℝ) ^ 200 * (3 : ℝ) ^ 75) * ((2 : ℝ) ^ 232 * (3 : ℝ) ^ 69) := by
    rw [show (24 : ℝ) = (2 : ℝ) ^ 3 * 3 by norm_num, mul_pow, ← pow_mul,
      show 3 * 144 = 200 + 232 by norm_num, pow_add,
      show (144 : ℕ) = 75 + 69 by norm_num, pow_add]
    ac_rfl
  rw [hLfac, hRfac] at hmul
  have hcleared : (Real.sqrt 2 + 1) ^ 72 * (Real.sqrt 3 - 1) ^ 36 * Real.pi ^ 162 ≤
      (2 : ℝ) ^ 232 * (3 : ℝ) ^ 69 :=
    le_of_mul_le_mul_left hmul (by positivity)
  have hnum_low : (2.4142 : ℝ) ^ 72 * (0.732 : ℝ) ^ 36 * (3.1415 : ℝ) ^ 162 ≤
      (Real.sqrt 2 + 1) ^ 72 * (Real.sqrt 3 - 1) ^ 36 * Real.pi ^ 162 :=
    mul_le_mul
      (mul_le_mul
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hsqrt2_gt]) 72)
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hsqrt3_gt]) 36)
        (pow_nonneg (by norm_num) 36)
        (pow_nonneg (by linarith only [hsqrt2_gt]) 72))
      (pow_le_pow_left₀ (by norm_num) hpi_gt.le 162)
      (pow_nonneg (by norm_num) 162)
      (mul_nonneg (pow_nonneg (by linarith only [hsqrt2_gt]) 72) (pow_nonneg (by linarith only [hsqrt3_gt]) 36))
  -- Compare cube roots: 2^232 * 3^69 = 2 * (2^77 * 3^23)^3 vs (2.4142^24 * 0.732^12 * 3.1415^54)^3
  have ha : (1.36 : ℝ) * (2 : ℝ) ^ 30 ≤ (2.4142 : ℝ) ^ 24 := by
    have h1 : (5.82 : ℝ) ≤ (2.4142 : ℝ) ^ 2 := by norm_num
    have h2 : (33.8 : ℝ) ≤ (5.82 : ℝ) ^ 2 := by norm_num
    have h3 : (1142 : ℝ) ≤ (33.8 : ℝ) ^ 2 := by norm_num
    have h4 : (1.11 : ℝ) * (2 : ℝ) ^ 10 ≤ (2.4142 : ℝ) ^ 8 := by
      calc (1.11 : ℝ) * (2 : ℝ) ^ 10 ≤ 1142 := by norm_num
        _ ≤ (33.8 : ℝ) ^ 2 := h3
        _ ≤ ((5.82 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
        _ ≤ (((2.4142 : ℝ) ^ 2) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 2) 2
        _ = (2.4142 : ℝ) ^ 8 := by rw [← pow_mul, ← pow_mul]
    calc (1.36 : ℝ) * (2 : ℝ) ^ 30 ≤ (1.11 : ℝ) ^ 3 * (2 : ℝ) ^ 30 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((1.11 : ℝ) * (2 : ℝ) ^ 10) ^ 3 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((2.4142 : ℝ) ^ 8) ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
      _ = (2.4142 : ℝ) ^ 24 := by rw [← pow_mul]
  have hb : (1.49 : ℝ) ≤ (0.732 : ℝ) ^ 12 * (2 : ℝ) ^ 6 := by
    have h1 : (0.535 : ℝ) ≤ (0.732 : ℝ) ^ 2 := by norm_num
    have h2 : (0.153 : ℝ) ≤ (0.535 : ℝ) ^ 3 := by norm_num
    have h3 : (0.0234 : ℝ) ≤ (0.153 : ℝ) ^ 2 := by norm_num
    have h12 : (0.0234 : ℝ) ≤ (0.732 : ℝ) ^ 12 := by
      calc (0.0234 : ℝ) ≤ (0.153 : ℝ) ^ 2 := h3
        _ ≤ ((0.535 : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
        _ ≤ (((0.732 : ℝ) ^ 2) ^ 3) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 3) 2
        _ = (0.732 : ℝ) ^ 12 := by rw [← pow_mul, ← pow_mul]
    calc (1.49 : ℝ) ≤ (0.0234 : ℝ) * (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (0.732 : ℝ) ^ 12 * (2 : ℝ) ^ 6 := mul_le_mul_of_nonneg_right h12 (by positivity)
  have hc : (4.4 : ℝ) * (2 : ℝ) ^ 87 ≤ (3.1415 : ℝ) ^ 54 := by
    have h1 : (31 : ℝ) ≤ (3.1415 : ℝ) ^ 3 := by norm_num
    have h2 : (29790 : ℝ) ≤ (31 : ℝ) ^ 3 := by norm_num
    have h3 : (29 : ℝ) * (2 : ℝ) ^ 10 ≤ (3.1415 : ℝ) ^ 9 := by
      calc (29 : ℝ) * (2 : ℝ) ^ 10 ≤ 29790 := by norm_num
        _ ≤ (31 : ℝ) ^ 3 := h2
        _ ≤ ((3.1415 : ℝ) ^ 3) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
        _ = (3.1415 : ℝ) ^ 9 := by rw [← pow_mul]
    have h4 : (1.64 : ℝ) * (2 : ℝ) ^ 29 ≤ (3.1415 : ℝ) ^ 18 := by
      calc (1.64 : ℝ) * (2 : ℝ) ^ 29 = ((1.64 : ℝ) * (2 : ℝ) ^ 9) * (2 : ℝ) ^ 20 := by
            rw [mul_assoc, ← pow_add]
        _ ≤ (29 : ℝ) ^ 2 * (2 : ℝ) ^ 20 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = ((29 : ℝ) * (2 : ℝ) ^ 10) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ ((3.1415 : ℝ) ^ 9) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        _ = (3.1415 : ℝ) ^ 18 := by rw [← pow_mul]
    calc (4.4 : ℝ) * (2 : ℝ) ^ 87 ≤ (1.64 : ℝ) ^ 3 * (2 : ℝ) ^ 87 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((1.64 : ℝ) * (2 : ℝ) ^ 29) ^ 3 := by rw [mul_pow, ← pow_mul]
      _ ≤ ((3.1415 : ℝ) ^ 18) ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
      _ = (3.1415 : ℝ) ^ 54 := by rw [← pow_mul]
  have hstep1 : (1.3 : ℝ) * ((2 : ℝ) ^ 77 * (3 : ℝ) ^ 23) <
      (2.4142 : ℝ) ^ 24 * (0.732 : ℝ) ^ 12 * (3.1415 : ℝ) ^ 54 := by
    have hL1 : (1.3 : ℝ) * ((2 : ℝ) ^ 77 * (3 : ℝ) ^ 23) < (3.9 : ℝ) * (2 : ℝ) ^ 112 := by
      have hrew : (1.3 : ℝ) * ((2 : ℝ) ^ 77 * (3 : ℝ) ^ 23) =
          ((3.9 : ℝ) * (2 : ℝ) ^ 77) * (3 : ℝ) ^ 22 := by
        rw [show (23 : ℕ) = 22 + 1 from rfl, pow_succ]
        calc (1.3 : ℝ) * ((2 : ℝ) ^ 77 * ((3 : ℝ) ^ 22 * 3))
            = (((1.3 : ℝ) * 3) * (2 : ℝ) ^ 77) * (3 : ℝ) ^ 22 := by ac_rfl
          _ = ((3.9 : ℝ) * (2 : ℝ) ^ 77) * (3 : ℝ) ^ 22 := by
              rw [show (1.3 : ℝ) * 3 = 3.9 by norm_num]
      rw [hrew]
      calc ((3.9 : ℝ) * (2 : ℝ) ^ 77) * (3 : ℝ) ^ 22
          < ((3.9 : ℝ) * (2 : ℝ) ^ 77) * (2 : ℝ) ^ 35 :=
            mul_lt_mul_of_pos_left three_pow_22_lt_two_pow_35 (by positivity)
        _ = (3.9 : ℝ) * (2 : ℝ) ^ 112 := by rw [mul_assoc, ← pow_add]
    have hR1 : (4.45 : ℝ) * (2 : ℝ) ^ 112 ≤
        (2.4142 : ℝ) ^ 24 * (0.732 : ℝ) ^ 12 * (3.1415 : ℝ) ^ 54 := by
      have hmul_abc := mul_le_mul
        (mul_le_mul ha hb (by positivity) (by positivity))
        hc (by positivity) (by positivity)
      have hrewL : (1.36 : ℝ) * (2 : ℝ) ^ 30 * (1.49 : ℝ) * ((4.4 : ℝ) * (2 : ℝ) ^ 87) =
          (((1.36 : ℝ) * 1.49 * 4.4 / 2) * (2 : ℝ) ^ 112) * (2 : ℝ) ^ 6 := by
        have h118 : (2 : ℝ) ^ 30 * (2 : ℝ) ^ 87 = (2 : ℝ) ^ 117 := by rw [← pow_add]
        have h117 : (2 : ℝ) ^ 117 = (2 : ℝ) ^ 112 * (2 : ℝ) ^ 5 := by rw [← pow_add]
        have h6 : (2 : ℝ) ^ 6 = 2 * (2 : ℝ) ^ 5 := by rw [pow_succ']
        calc (1.36 : ℝ) * (2 : ℝ) ^ 30 * (1.49 : ℝ) * ((4.4 : ℝ) * (2 : ℝ) ^ 87)
            = ((1.36 : ℝ) * 1.49 * 4.4) * ((2 : ℝ) ^ 30 * (2 : ℝ) ^ 87) := by ac_rfl
          _ = ((1.36 : ℝ) * 1.49 * 4.4) * ((2 : ℝ) ^ 112 * (2 : ℝ) ^ 5) := by rw [h118, h117]
          _ = (((1.36 : ℝ) * 1.49 * 4.4 / 2) * (2 : ℝ) ^ 112) * (2 * (2 : ℝ) ^ 5) := by
              have hhalf : (1.36 : ℝ) * 1.49 * 4.4 = ((1.36 : ℝ) * 1.49 * 4.4 / 2) * 2 := by norm_num
              conv_lhs => rw [hhalf]
              ac_rfl
          _ = (((1.36 : ℝ) * 1.49 * 4.4 / 2) * (2 : ℝ) ^ 112) * (2 : ℝ) ^ 6 := by rw [← h6]
      have hrewR : (2.4142 : ℝ) ^ 24 * ((0.732 : ℝ) ^ 12 * (2 : ℝ) ^ 6) * (3.1415 : ℝ) ^ 54 =
          ((2.4142 : ℝ) ^ 24 * (0.732 : ℝ) ^ 12 * (3.1415 : ℝ) ^ 54) * (2 : ℝ) ^ 6 := by ac_rfl
      rw [hrewL, hrewR] at hmul_abc
      have hdiv := le_of_mul_le_mul_right hmul_abc (by positivity : (0 : ℝ) < (2 : ℝ) ^ 6)
      exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hdiv
    have hmid : (3.9 : ℝ) * (2 : ℝ) ^ 112 < (4.45 : ℝ) * (2 : ℝ) ^ 112 :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    exact lt_trans hL1 (lt_of_lt_of_le hmid hR1)
  have hstep3 := pow_lt_pow_left₀ hstep1 (by positivity) (by norm_num : 3 ≠ 0)
  have hcontra : (2 : ℝ) ^ 232 * (3 : ℝ) ^ 69 < (2.4142 : ℝ) ^ 72 * (0.732 : ℝ) ^ 36 * (3.1415 : ℝ) ^ 162 := by
    calc (2 : ℝ) ^ 232 * (3 : ℝ) ^ 69
        = (2 : ℝ) * ((2 : ℝ) ^ 77 * (3 : ℝ) ^ 23) ^ 3 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ']
      _ < (1.3 : ℝ) ^ 3 * ((2 : ℝ) ^ 77 * (3 : ℝ) ^ 23) ^ 3 :=
          mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = ((1.3 : ℝ) * ((2 : ℝ) ^ 77 * (3 : ℝ) ^ 23)) ^ 3 := by rw [← mul_pow]
      _ < ((2.4142 : ℝ) ^ 24 * (0.732 : ℝ) ^ 12 * (3.1415 : ℝ) ^ 54) ^ 3 := hstep3
      _ = (2.4142 : ℝ) ^ 72 * (0.732 : ℝ) ^ 36 * (3.1415 : ℝ) ^ 162 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  exact lt_irrefl _ (lt_of_le_of_lt (le_trans hnum_low hcleared) hcontra)
