import OMAStatements.S_mo_363550

open OMA.S_mo_363550 MeasureTheory

namespace OMA.P_mo_363550

/-! ### Step 1: Bessel integral representation for `besselJ1` -/

private lemma integral_sin_pow_halfPi (k : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (2 * k + 2) =
      ((2 * k + 1).factorial : ℝ) /
        ((2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
  induction k with
  | zero =>
    have h0 : ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ 2 = Real.pi / 4 := by
      have h := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi / 2) 0
      simp only [Nat.zero_add, pow_one, Real.sin_zero, zero_mul, Real.sin_pi_div_two,
        Real.cos_pi_div_two, mul_zero, sub_self, zero_div, pow_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
      linarith
    rw [show 2 * 0 + 2 = 2 by rfl, h0]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  | succ k ih =>
    have hstep := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi / 2) (2 * k + 2)
    have hbd : (Real.sin 0 ^ (2 * k + 2 + 1) * Real.cos 0 -
        Real.sin (Real.pi / 2) ^ (2 * k + 2 + 1) * Real.cos (Real.pi / 2)) /
        (↑(2 * k + 2) + 2) = 0 := by
      simp [Real.sin_zero, Real.cos_pi_div_two]
    rw [hbd, zero_add] at hstep
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring, hstep, mul_left_comm, ih]
    have hf1 : ((2 * (k + 1) + 1).factorial : ℝ) =
        ((2 * k + 3 : ℝ) * (2 * k + 2 : ℝ)) * ((2 * k + 1).factorial : ℝ) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hk2 : (((k + 1 + 1).factorial : ℝ)) = (k + 2 : ℝ) * ((k + 1).factorial : ℝ) := by
      rw [show k + 1 + 1 = (k + 1) + 1 by rfl, Nat.factorial_succ]
      push_cast
      ring
    rw [hf1, hk2]
    have hpow : (2 : ℝ) ^ (2 * (k + 1) + 1) = (2 : ℝ) ^ (2 * k + 1) * 4 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
      norm_num
    rw [hpow]
    have hne : (↑(2 * k + 2) + 2 : ℝ) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1ne : (k + 1 : ℝ) ≠ 0 := by positivity
    have hk2ne : (k + 2 : ℝ) ≠ 0 := by positivity
    have hfac_succ : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac_succ]
    push_cast
    field_simp [hne, hne2, hfk, hk1ne, hk2ne]
    ring

private lemma besselJ1_integral (z : ℝ) :
    besselJ1 z = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ * Real.sin (z * Real.sin θ) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc 0 (Real.pi / 2))
  let term : ℕ → ℝ → ℝ := fun k θ =>
    ((-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * Real.sin θ ^ (2 * k + 2)
  have hsum_point : ∀ θ : ℝ,
      HasSum (fun k => term k θ) (Real.sin θ * Real.sin (z * Real.sin θ)) := by
    intro θ
    have hs := (Real.hasSum_sin (z * Real.sin θ)).mul_left (Real.sin θ)
    refine hs.congr_fun fun k => ?_
    dsimp [term]
    rw [mul_pow, show 2 * k + 2 = (2 * k + 1) + 1 by ring, pow_succ]
    ring
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (term k) μ₀ :=
    fun k => (Continuous.aestronglyMeasurable (by fun_prop))
  have hbound : ∀ k : ℕ, ∀ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
      ‖term k θ‖ ≤ |z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    intro k θ _
    simp only [term, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Nat.abs_cast]
    have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have hsp : |Real.sin θ| ^ (2 * k + 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) hs1
    calc
      |z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * |Real.sin θ| ^ (2 * k + 2)
          ≤ |z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) * 1 := by
            gcongr
      _ = |z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := mul_one _
  have hsumm_num : Summable (fun k : ℕ => |z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
    refine (Real.hasSum_sin |z|).summable.abs.congr fun k => ?_
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg (abs_nonneg z) _), Nat.abs_cast]
  have hsumm_norm : ∑' k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ₀ ≠ ⊤ := by
    have hμ₀ : μ₀ Set.univ = ENNReal.ofReal (Real.pi / 2) := by
      simp [μ₀, Real.volume_Ioc]
    have hle : ∀ k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ₀ ≤
        ENNReal.ofReal ((Real.pi / 2) * (|z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) := by
      intro k
      calc
        ∫⁻ θ, ‖term k θ‖ₑ ∂μ₀
            ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (|z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) ∂μ₀ := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hbound k θ hθ)
        _ = ENNReal.ofReal (|z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * μ₀ Set.univ := by
              rw [lintegral_const]
        _ = ENNReal.ofReal ((Real.pi / 2) * (|z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) := by
              rw [hμ₀, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    have hsumm_pi : Summable (fun k => (Real.pi / 2) * (|z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) :=
      hsumm_num.mul_left _
    have htsum_le : (∑' k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ₀) ≤
        ∑' k : ℕ, ENNReal.ofReal ((Real.pi / 2) * (|z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) :=
      ENNReal.tsum_le_tsum hle
    have htsum_eq :
        (∑' k : ℕ, ENNReal.ofReal ((Real.pi / 2) * (|z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)))) =
        ENNReal.ofReal (∑' k : ℕ, (Real.pi / 2) * (|z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm_pi).symm
    rw [htsum_eq] at htsum_le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
  have hint_tsum : ∫ θ, (∑' k, term k θ) ∂μ₀ = ∑' k, ∫ θ, term k θ ∂μ₀ :=
    MeasureTheory.integral_tsum hmeas hsumm_norm
  have hfun_eq : (fun θ => Real.sin θ * Real.sin (z * Real.sin θ)) = (fun θ => ∑' k, term k θ) := by
    ext θ; exact (hsum_point θ).tsum_eq.symm
  rw [intervalIntegral.integral_of_le (by positivity), hfun_eq]
  change besselJ1 z = (2 / Real.pi) * ∫ θ, (∑' k, term k θ) ∂μ₀
  rw [hint_tsum]
  have hmul : (2 / Real.pi) * ∑' k, ∫ θ, term k θ ∂μ₀ =
      ∑' k, (2 / Real.pi) * ∫ θ, term k θ ∂μ₀ := by
    have hsumm_int : Summable (fun k => ∫ θ, term k θ ∂μ₀) := by
      refine Summable.of_norm_bounded (hsumm_num.mul_left (Real.pi / 2)) fun k => ?_
      have hnorm : ‖∫ θ, term k θ ∂μ₀‖ ≤ ∫ θ, ‖term k θ‖ ∂μ₀ := norm_integral_le_integral_norm _
      have hint_bound : ∫ θ, ‖term k θ‖ ∂μ₀ ≤
          (Real.pi / 2) * (|z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
        have hconst : Integrable (fun _ : ℝ => |z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) μ₀ :=
          integrable_const _
        have hle_ae : ∀ᵐ θ ∂μ₀, ‖term k θ‖ ≤ |z| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
          exact hbound k θ hθ
        have h1 := integral_mono_ae ((Continuous.integrableOn_Ioc (by fun_prop)).norm) hconst hle_ae
        simpa [μ₀, Real.volume_Ioc, smul_eq_mul, mul_comm, max_eq_left Real.pi_div_two_pos.le] using h1
      exact hnorm.trans hint_bound
    exact (hsumm_int.hasSum.mul_left (2 / Real.pi)).tsum_eq.symm
  rw [hmul]
  simp only [besselJ1]
  congr 1
  ext k
  have hcoeff : ∫ θ, term k θ ∂μ₀ =
      ((-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
        ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (2 * k + 2) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    change ∫ θ, ((-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
        Real.sin θ ^ (2 * k + 2) ∂μ₀ = _
    rw [integral_const_mul]
  rw [hcoeff]
  have hwallis := integral_sin_pow_halfPi k
  symm
  calc
    (2 / Real.pi) * (((-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
        ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (2 * k + 2))
        = ((-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
            ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (2 * k + 2)) := by ring
    _ = ((-1 : ℝ) ^ k * z ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
          (((2 * k + 1).factorial : ℝ) /
            ((2 : ℝ) ^ (2 * k + 1) * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))) := by
          rw [hwallis]
    _ = (-1 : ℝ) ^ k * (z / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
          have hfac : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [div_pow]
          field_simp [hfac]

/-! ### Step 2: Uniform and decay bounds on `besselJ1` and `gKern` -/

private lemma abs_besselJ1_le_abs (z : ℝ) : |besselJ1 z| ≤ |z| := by
  rw [besselJ1_integral]
  have h1 : |∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ * Real.sin (z * Real.sin θ)| ≤
      |z| * |(Real.pi / 2) - 0| := by
    change ‖∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ * Real.sin (z * Real.sin θ)‖ ≤ _
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hsin : |Real.sin (z * Real.sin θ)| ≤ |z * Real.sin θ| := Real.abs_sin_le_abs
    calc
      |Real.sin θ| * |Real.sin (z * Real.sin θ)|
          ≤ 1 * |z * Real.sin θ| := mul_le_mul (Real.abs_sin_le_one _) hsin (abs_nonneg _) zero_le_one
      _ = |z| * |Real.sin θ| := by rw [one_mul, abs_mul]
      _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |z| := mul_one _
  rw [sub_zero, abs_of_pos Real.pi_div_two_pos] at h1
  rw [abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
  calc
    2 / Real.pi * |∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ * Real.sin (z * Real.sin θ)|
        ≤ 2 / Real.pi * (|z| * (Real.pi / 2)) := by gcongr
    _ = |z| := by field_simp [Real.pi_ne_zero]

private lemma abs_besselJ1_decay {z : ℝ} (hz : 4 ≤ z) :
    |besselJ1 z| ≤ 3 * z ^ (-(1 / 2 : ℝ)) := by
  rw [besselJ1_integral]
  let δ : ℝ := z ^ (-(1 / 2 : ℝ))
  have hzpos : 0 < z := by linarith
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hzpos _
  have hδ_sq : δ ^ 2 = z⁻¹ := by
    dsimp [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hzpos.le]
    norm_num
    exact Real.rpow_neg_one z
  have hδ_le_half : δ ≤ 1 / 2 := by
    have hzinv : z⁻¹ ≤ (1 / 2 : ℝ) ^ 2 := by
      have : z⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hz
      linarith
    have hsq : δ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [hδ_sq]; exact hzinv
    nlinarith [sq_nonneg δ]
  let a : ℝ := Real.pi / 2 - δ
  have ha0 : 0 ≤ a := by dsimp [a]; linarith [Real.pi_gt_three, hδ_le_half]
  have ha_lt : a < Real.pi / 2 := by dsimp [a]; linarith [hδpos]
  have hsplit : (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ * Real.sin (z * Real.sin θ)) =
      (∫ θ in (0 : ℝ)..a, Real.sin θ * Real.sin (z * Real.sin θ)) +
      (∫ θ in a..Real.pi / 2, Real.sin θ * Real.sin (z * Real.sin θ)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals] <;>
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have htail : |∫ θ in a..Real.pi / 2, Real.sin θ * Real.sin (z * Real.sin θ)| ≤ δ := by
    have h1 : ‖∫ θ in a..Real.pi / 2, Real.sin θ * Real.sin (z * Real.sin θ)‖ ≤
        1 * |Real.pi / 2 - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
    rw [Real.norm_eq_abs, one_mul, show Real.pi / 2 - a = δ by simp [a],
      abs_of_pos hδpos] at h1
    exact h1
  have hcos_ne : ∀ θ ∈ Set.uIcc 0 a, Real.cos θ ≠ 0 := by
    intro θ hθ
    rw [Set.uIcc_of_le ha0] at hθ
    have hgt : -(Real.pi / 2) < θ := by linarith [hθ.1, Real.pi_pos]
    have hlt : θ < Real.pi / 2 := lt_of_le_of_lt hθ.2 ha_lt
    exact (Real.cos_pos_of_mem_Ioo ⟨hgt, hlt⟩).ne'
  let F : ℝ → ℝ := fun θ => -(Real.tan θ / z) * Real.cos (z * Real.sin θ)
  let R : ℝ → ℝ := fun θ => (1 / (z * Real.cos θ ^ 2)) * Real.cos (z * Real.sin θ)
  have hderiv : ∀ θ ∈ Set.uIcc 0 a,
      HasDerivAt F (Real.sin θ * Real.sin (z * Real.sin θ) - R θ) θ := by
    intro θ hθ
    have hcos := hcos_ne θ hθ
    have htan : HasDerivAt (fun t => -(Real.tan t / z)) (-(1 / (z * Real.cos θ ^ 2))) θ :=
      ((Real.hasDerivAt_tan hcos).div_const z).neg.congr_deriv (by rw [one_div]; ring)
    have hcosz : HasDerivAt (fun t => Real.cos (z * Real.sin t))
        (-Real.sin (z * Real.sin θ) * (z * Real.cos θ)) θ := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_cos (z * Real.sin θ)).comp θ ((Real.hasDerivAt_sin θ).const_mul z)
    exact (htan.mul hcosz).congr_deriv (by
      simp only [R, Real.tan_eq_sin_div_cos]
      field_simp [hcos, hzpos.ne']
      ring)
  have hIntR : IntervalIntegrable R volume 0 a := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
    refine ContinuousOn.div continuousOn_const
      (ContinuousOn.mul continuousOn_const ((Real.continuous_cos.continuousOn).pow 2)) ?_
    intro θ hθ
    exact mul_ne_zero hzpos.ne' (pow_ne_zero 2 (hcos_ne θ hθ))
  have hIntMain : IntervalIntegrable (fun θ => Real.sin θ * Real.sin (z * Real.sin θ)) volume 0 a :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hIntMain.sub hIntR)
  rw [intervalIntegral.integral_sub hIntMain hIntR] at hftc
  have hhead_eq : ∫ θ in (0 : ℝ)..a, Real.sin θ * Real.sin (z * Real.sin θ) =
      (F a - F 0) + ∫ θ in (0 : ℝ)..a, R θ := by linarith
  have hF0 : F 0 = 0 := by simp [F]
  have hFa : |F a| ≤ Real.tan a / z := by
    simp only [F, abs_mul, abs_neg, abs_div]
    have htan_nn : 0 ≤ Real.tan a := Real.tan_nonneg_of_nonneg_of_le_pi_div_two ha0 ha_lt.le
    rw [abs_of_nonneg htan_nn, abs_of_pos hzpos]
    exact mul_le_of_le_one_right (div_nonneg htan_nn hzpos.le) (Real.abs_cos_le_one _)
  have hIntTan : ∫ θ in (0 : ℝ)..a, 1 / (z * Real.cos θ ^ 2) = Real.tan a / z := by
    have hd : ∀ θ ∈ Set.uIcc 0 a,
        HasDerivAt (fun t => Real.tan t / z) (1 / (z * Real.cos θ ^ 2)) θ := by
      intro θ hθ
      exact ((Real.hasDerivAt_tan (hcos_ne θ hθ)).div_const z).congr_deriv (by rw [one_div]; ring)
    have hIntT : IntervalIntegrable (fun θ => 1 / (z * Real.cos θ ^ 2)) volume 0 a := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div continuousOn_const
        (ContinuousOn.mul continuousOn_const ((Real.continuous_cos.continuousOn).pow 2)) ?_
      intro θ hθ
      exact mul_ne_zero hzpos.ne' (pow_ne_zero 2 (hcos_ne θ hθ))
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hIntT
    simpa using h2
  have hR_bound : |∫ θ in (0 : ℝ)..a, R θ| ≤ Real.tan a / z := by
    have hle : ∫ θ in (0 : ℝ)..a, |R θ| ≤ ∫ θ in (0 : ℝ)..a, 1 / (z * Real.cos θ ^ 2) := by
      refine intervalIntegral.integral_mono_on ha0 hIntR.abs ?_ fun θ _ => ?_
      · refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.div continuousOn_const
          (ContinuousOn.mul continuousOn_const ((Real.continuous_cos.continuousOn).pow 2)) ?_
        intro θ hθ
        exact mul_ne_zero hzpos.ne' (pow_ne_zero 2 (hcos_ne θ hθ))
      · simp only [R, abs_mul]
        have hnn : 0 ≤ 1 / (z * Real.cos θ ^ 2) := by positivity
        rw [abs_of_nonneg hnn]
        exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
    have habs : |∫ θ in (0 : ℝ)..a, R θ| ≤ ∫ θ in (0 : ℝ)..a, |R θ| :=
      intervalIntegral.abs_integral_le_integral_abs ha0
    linarith [habs, hle, hIntTan]
  have htan_a : Real.tan a ≤ Real.pi / (2 * δ) := by
    have hsinδ : 2 / Real.pi * δ ≤ Real.sin δ :=
      Real.mul_le_sin hδpos.le (by linarith [Real.pi_gt_three, hδ_le_half])
    have hsin_a_eq : Real.cos δ = Real.sin a := by
      rw [show a = Real.pi / 2 - δ by rfl, Real.sin_pi_div_two_sub]
    have hcos_a_eq : Real.sin δ = Real.cos a := by
      rw [show a = Real.pi / 2 - δ by rfl, Real.cos_pi_div_two_sub]
    rw [Real.tan_eq_sin_div_cos, ← hsin_a_eq, ← hcos_a_eq]
    have hsin_pos : 0 < Real.sin δ := lt_of_lt_of_le (by positivity) hsinδ
    calc
      Real.cos δ / Real.sin δ ≤ 1 / Real.sin δ := by gcongr; exact Real.cos_le_one _
      _ ≤ 1 / (2 / Real.pi * δ) := by gcongr
      _ = Real.pi / (2 * δ) := by field_simp [Real.pi_ne_zero, hδpos.ne']
  have hhead : |∫ θ in (0 : ℝ)..a, Real.sin θ * Real.sin (z * Real.sin θ)| ≤ Real.pi / (z * δ) := by
    rw [hhead_eq, hF0, sub_zero]
    calc
      |F a + ∫ θ in (0 : ℝ)..a, R θ| ≤ |F a| + |∫ θ in (0 : ℝ)..a, R θ| := abs_add_le _ _
      _ ≤ Real.tan a / z + Real.tan a / z := add_le_add hFa hR_bound
      _ = 2 * Real.tan a / z := by ring
      _ ≤ 2 * (Real.pi / (2 * δ)) / z := by gcongr
      _ = Real.pi / (z * δ) := by field_simp [hδpos.ne', hzpos.ne']
  have hzδ : 1 / (z * δ) = δ := by
    have : z * δ ^ 2 = 1 := by rw [hδ_sq, mul_inv_cancel₀ hzpos.ne']
    field_simp [hzpos.ne', hδpos.ne']
    linarith
  rw [hsplit, abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
  calc
    2 / Real.pi * |(∫ θ in (0 : ℝ)..a, Real.sin θ * Real.sin (z * Real.sin θ)) +
        (∫ θ in a..Real.pi / 2, Real.sin θ * Real.sin (z * Real.sin θ))|
        ≤ 2 / Real.pi * (|∫ θ in (0 : ℝ)..a, Real.sin θ * Real.sin (z * Real.sin θ)| +
            |∫ θ in a..Real.pi / 2, Real.sin θ * Real.sin (z * Real.sin θ)|) := by
          gcongr; exact abs_add_le _ _
    _ ≤ 2 / Real.pi * (Real.pi / (z * δ) + δ) := by gcongr
    _ = 2 / Real.pi * (Real.pi * δ + δ) := by
          rw [show Real.pi / (z * δ) = Real.pi * (1 / (z * δ)) by ring, hzδ]
    _ = (2 + 2 / Real.pi) * δ := by field_simp [Real.pi_ne_zero]
    _ ≤ 3 * δ := by
          have hpi3 : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
          nlinarith [hδpos]

private noncomputable def gKern (t : ℝ) : ℝ := besselKernel 1 t

private lemma besselKernel_eq_gKern {x y : ℝ} : besselKernel x y = gKern (x * y) := by
  simp [gKern, besselKernel]

private lemma gKern_bound_small {t : ℝ} (ht : 0 < t) : |gKern t| ≤ 2 := by
  simp only [gKern, besselKernel, one_mul, ht.ne', ↓reduceIte, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr ht)]
  have h1 := abs_besselJ1_le_abs (2 * Real.sqrt t)
  have h2 : |2 * Real.sqrt t| = 2 * Real.sqrt t := abs_of_nonneg (by positivity)
  rw [h2] at h1
  exact div_le_of_le_mul₀ (Real.sqrt_nonneg t) (by norm_num) h1

private lemma gKern_bound_large {t : ℝ} (ht : 4 ≤ t) :
    |gKern t| ≤ 3 * t ^ (-(3 / 4 : ℝ)) := by
  have htpos : 0 < t := by linarith
  have hsq2 : 2 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith)
  have hz4 : 4 ≤ 2 * Real.sqrt t := by linarith
  have hd := abs_besselJ1_decay hz4
  simp only [gKern, besselKernel, one_mul, htpos.ne', ↓reduceIte, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr htpos)]
  have hr1 : Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
  have hr2 : (2 * Real.sqrt t) ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 4 : ℝ)) := by
    calc
      (2 * Real.sqrt t) ^ (-(1 / 2 : ℝ)) ≤ (Real.sqrt t) ^ (-(1 / 2 : ℝ)) := by
        apply Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr htpos) (by linarith [Real.sqrt_nonneg t])
        norm_num
      _ = (t ^ (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by rw [hr1]
      _ = t ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_mul htpos.le]; norm_num
  calc
    |besselJ1 (2 * Real.sqrt t)| / Real.sqrt t
        ≤ (3 * (2 * Real.sqrt t) ^ (-(1 / 2 : ℝ))) / Real.sqrt t := by gcongr
    _ ≤ (3 * t ^ (-(1 / 4 : ℝ))) / t ^ (1 / 2 : ℝ) := by
          rw [← hr1]; gcongr
    _ = 3 * t ^ (-(3 / 4 : ℝ)) := by
          rw [mul_div_assoc, ← Real.rpow_sub htpos]
          norm_num

/-! ### Step 3: Measurability, integrability, and scaling -/

private lemma measurable_besselJ1 : Measurable besselJ1 := by
  refine Measurable.tsum fun k => ?_
  exact (measurable_const.mul ((measurable_id.div_const 2).pow_const _)).div_const _

private lemma measurable_gKern : Measurable gKern := by
  have heq : gKern = fun t => if t = 0 then 1 else besselJ1 (2 * Real.sqrt t) / Real.sqrt t := by
    ext t; simp [gKern, besselKernel]
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_besselJ1.comp ((measurable_const_mul 2).comp Real.continuous_sqrt.measurable)).div
      Real.continuous_sqrt.measurable)

private lemma measurable_besselKernel : Measurable (Function.uncurry besselKernel) := by
  have heq : Function.uncurry besselKernel = fun p : ℝ × ℝ => gKern (p.1 * p.2) := by
    ext ⟨x, y⟩; exact besselKernel_eq_gKern
  rw [heq]
  exact measurable_gKern.comp measurable_mul

private lemma integrable_gKern_weight :
    Integrable (fun t => |gKern t| * t ^ (-(1 / 2 : ℝ))) muPos := by
  have hmeas : AEStronglyMeasurable (fun t => |gKern t| * t ^ (-(1 / 2 : ℝ))) muPos :=
    ((measurable_gKern.abs).mul (measurable_id.pow_const _)).aestronglyMeasurable
  have hIoc : IntegrableOn (fun t => |gKern t| * t ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 4) := by
    refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num) |>.mp
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 4) (r := -(1 / 2 : ℝ))
        (by norm_num)))).const_mul 2)
      (hmeas.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.1.le _))]
    exact mul_le_mul_of_nonneg_right (gKern_bound_small ht.1) (Real.rpow_nonneg ht.1.le _)
  have hIoi : IntegrableOn (fun t => |gKern t| * t ^ (-(1 / 2 : ℝ))) (Set.Ioi 4) := by
    have hr : IntegrableOn (fun t : ℝ => 3 * t ^ (-(5 / 4 : ℝ))) (Set.Ioi 4) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1)
        (by norm_num : (0 : ℝ) < 4)).const_mul 3
    refine Integrable.mono' hr
      (hmeas.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi (by norm_num)) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans (by norm_num) ht
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg htpos.le _))]
    calc
      |gKern t| * t ^ (-(1 / 2 : ℝ)) ≤ (3 * t ^ (-(3 / 4 : ℝ))) * t ^ (-(1 / 2 : ℝ)) := by
        gcongr; exact gKern_bound_large ht.le
      _ = 3 * t ^ (-(5 / 4 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add htpos]
        norm_num
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 4 ∪ Set.Ioi 4 := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t 4 with hle | hgt
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr hgt
    · rintro (⟨ht, _⟩ | hgt)
      · exact ht
      · exact lt_trans (by norm_num) hgt
  change IntegrableOn (fun t => |gKern t| * t ^ (-(1 / 2 : ℝ))) (Set.Ioi 0)
  rw [hunion]
  exact hIoc.union hIoi

private lemma memLp_besselKernel_left {x : ℝ} (hx : 0 < x) :
    MemLp (fun y => besselKernel x y) 2 muPos := by
  have hmeas_b : AEStronglyMeasurable (fun y => besselKernel x y) muPos := by
    have h0 : AEStronglyMeasurable (fun y => gKern (x * y)) muPos :=
      (measurable_gKern.comp (measurable_const_mul x)).aestronglyMeasurable
    simpa [besselKernel_eq_gKern] using h0
  rw [memLp_two_iff_integrable_sq hmeas_b]
  have hfun : (fun y => besselKernel x y ^ 2) = fun y => gKern (x * y) ^ 2 := by
    ext y; simp [besselKernel_eq_gKern]
  rw [hfun]
  have hmeas_sq : AEStronglyMeasurable (fun y => gKern (x * y) ^ 2) muPos :=
    ((measurable_gKern.comp (measurable_const_mul x)).pow_const 2).aestronglyMeasurable
  have hIoc : IntegrableOn (fun y => gKern (x * y) ^ 2) (Set.Ioc 0 (4 / x)) := by
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (4 : ℝ)))
      (hmeas_sq.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hxy : 0 < x * y := mul_pos hx hy.1
    nlinarith [gKern_bound_small hxy, abs_nonneg (gKern (x * y)), sq_abs (gKern (x * y))]
  have hIoi : IntegrableOn (fun y => gKern (x * y) ^ 2) (Set.Ioi (4 / x)) := by
    have hr : IntegrableOn (fun y => 9 * x ^ (-(3 / 2 : ℝ)) * y ^ (-(3 / 2 : ℝ))) (Set.Ioi (4 / x)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1)
        (by positivity : 0 < 4 / x)).const_mul (9 * x ^ (-(3 / 2 : ℝ)))
    refine Integrable.mono' hr
      (hmeas_sq.mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi (by positivity)) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hypos : 0 < y := lt_trans (by positivity) hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h4xy : 4 ≤ x * y := by
      have : 4 / x < y := hy
      calc
        4 = x * (4 / x) := by field_simp [hx.ne']
        _ ≤ x * y := mul_le_mul_of_nonneg_left this.le hx.le
    have hbd := gKern_bound_large h4xy
    calc
      gKern (x * y) ^ 2 = |gKern (x * y)| ^ 2 := (sq_abs _).symm
      _ ≤ (3 * (x * y) ^ (-(3 / 4 : ℝ))) ^ 2 := by gcongr
      _ = 9 * ((x * y) ^ (-(3 / 4 : ℝ))) ^ 2 := by ring
      _ = 9 * (x * y) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
      _ = 9 * x ^ (-(3 / 2 : ℝ)) * y ^ (-(3 / 2 : ℝ)) := by
          rw [Real.mul_rpow hx.le hypos.le]; ring
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (4 / x) ∪ Set.Ioi (4 / x) := by
    ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hy
      rcases le_or_gt y (4 / x) with hle | hgt
      · exact Or.inl ⟨hy, hle⟩
      · exact Or.inr hgt
    · rintro (⟨hy, _⟩ | hgt)
      · exact hy
      · exact lt_trans (by positivity) hgt
  change IntegrableOn (fun y => gKern (x * y) ^ 2) (Set.Ioi 0)
  rw [hunion]
  exact hIoc.union hIoi

private lemma lintegral_comp_mul_Ioi {x : ℝ} (hx : 0 < x) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ y, f (x * y) ∂muPos = ENNReal.ofReal x⁻¹ * ∫⁻ t, f t ∂muPos := by
  have hmap : Measure.map (fun y => x * y) muPos = ENNReal.ofReal x⁻¹ • muPos := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul x) hs, Measure.smul_apply, smul_eq_mul]
    simp only [muPos, Measure.restrict_apply ((measurable_const_mul x) hs),
      Measure.restrict_apply hs]
    have hpre : ((fun y => x * y) ⁻¹' s) ∩ Set.Ioi 0 = (fun y => x * y) ⁻¹' (s ∩ Set.Ioi 0) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, and_congr_right_iff]
      intro _
      exact ⟨fun hy => mul_pos hx hy, fun hxy => pos_of_mul_pos_right hxy hx.le⟩
    rw [hpre, Real.volume_preimage_mul_left hx.ne', abs_of_pos (inv_pos.mpr hx)]
  have hlm := lintegral_map hf (measurable_const_mul x) (μ := muPos)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hlm
  exact hlm.symm

/-! ### Step 4: Schur's test and main theorem -/

end OMA.P_mo_363550

open OMA.P_mo_363550

theorem OMA.solution : type_of% @OMA.S_mo_363550.main := by
  let C : ℝ := ∫ t, |gKern t| * t ^ (-(1 / 2 : ℝ)) ∂muPos
  have hC_nn : 0 ≤ C := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.le _)
  have hC_eq : ENNReal.ofReal C = ∫⁻ t, ENNReal.ofReal (|gKern t| * t ^ (-(1 / 2 : ℝ))) ∂muPos := by
    rw [ofReal_integral_eq_lintegral_ofReal integrable_gKern_weight]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht.le _)
  have hscale : ∀ {x : ℝ}, 0 < x →
      ∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * y ^ (-(1 / 2 : ℝ))) ∂muPos =
        ENNReal.ofReal (C * x ^ (-(1 / 2 : ℝ))) := by
    intro x hx
    have hfun : ∀ᵐ y ∂muPos,
        ENNReal.ofReal (|gKern (x * y)| * y ^ (-(1 / 2 : ℝ))) =
          ENNReal.ofReal (x ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal (|gKern (x * y)| * (x * y) ^ (-(1 / 2 : ℝ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hypos : 0 < y := hy
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), Real.mul_rpow hx.le hypos.le]
      congr 1
      have hpow : x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hx]; norm_num
      calc
        |gKern (x * y)| * y ^ (-(1 / 2 : ℝ))
            = (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ))) * |gKern (x * y)| * y ^ (-(1 / 2 : ℝ)) := by
              rw [hpow, one_mul]
        _ = x ^ (1 / 2 : ℝ) * (|gKern (x * y)| * (x ^ (-(1 / 2 : ℝ)) * y ^ (-(1 / 2 : ℝ)))) := by
              ring
    have hm1 : Measurable (fun t => ENNReal.ofReal (|gKern t| * t ^ (-(1 / 2 : ℝ)))) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_gKern.abs.mul (measurable_id.pow_const _))
    rw [lintegral_congr_ae hfun,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_comp_mul_Ioi hx hm1, ← hC_eq, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hx.le _) (inv_nonneg.mpr hx.le))]
    congr 1
    have hpow : x ^ (1 / 2 : ℝ) * x⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]
      norm_num
    rw [hpow, mul_comm]
  let Af (f : Lp ℝ 2 muPos) (x : ℝ) : ℝ := ∫ y, besselKernel x y * f y ∂muPos
  have hf_int : ∀ (f : Lp ℝ 2 muPos) {x : ℝ}, 0 < x →
      Integrable (fun y => besselKernel x y * f y) muPos :=
    fun f x hx => (memLp_besselKernel_left hx).integrable_mul (Lp.memLp f)
  have hAf_meas : ∀ f : Lp ℝ 2 muPos, AEStronglyMeasurable (Af f) muPos := fun f =>
    ((measurable_besselKernel.stronglyMeasurable.aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable f).comp_snd)).integral_prod_right'
  have hAf_bound : ∀ f : Lp ℝ 2 muPos,
      eLpNorm (Af f) 2 muPos ≤ ENNReal.ofReal C * eLpNorm f 2 muPos := by
    intro f
    have hpt : ∀ x : ℝ, 0 < x →
        ENNReal.ofReal (Af f x ^ 2) ≤
          ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * x ^ (-(1 / 2 : ℝ)) *
            y ^ (1 / 2 : ℝ) * f y ^ 2) ∂muPos := by
      intro x hx
      have h1 : |Af f x| ≤ ∫ y, |gKern (x * y)| * |f y| ∂muPos := by
        calc
          |Af f x| = ‖∫ y, besselKernel x y * f y ∂muPos‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ y, ‖besselKernel x y * f y‖ ∂muPos := norm_integral_le_integral_norm _
          _ = ∫ y, |gKern (x * y)| * |f y| ∂muPos := by
              congr 1; ext y; simp [besselKernel_eq_gKern]
      have hint_abs : Integrable (fun y => |gKern (x * y)| * |f y|) muPos := by
        have h := (hf_int f hx).norm
        convert h using 1; ext y; simp [besselKernel_eq_gKern]
      have h2 : ENNReal.ofReal (Af f x ^ 2) ≤
          (∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * |f y|) ∂muPos) ^ (2 : ℝ) := by
        have heq_int : ENNReal.ofReal (∫ y, |gKern (x * y)| * |f y| ∂muPos) =
            ∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * |f y|) ∂muPos :=
          ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun y => by positivity)
        rw [← sq_abs (Af f x), ENNReal.ofReal_pow (abs_nonneg _) 2, ← ENNReal.rpow_natCast,
          Nat.cast_ofNat, ← heq_int]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) (by norm_num)
      let F : ℝ → ENNReal := fun y => (ENNReal.ofReal (|gKern (x * y)| * y ^ (-(1 / 2 : ℝ)))) ^ (1 / 2 : ℝ)
      let G : ℝ → ENNReal := fun y => (ENNReal.ofReal (|gKern (x * y)| * y ^ (1 / 2 : ℝ) * f y ^ 2)) ^ (1 / 2 : ℝ)
      have hFG : ∀ᵐ y ∂muPos, ENNReal.ofReal (|gKern (x * y)| * |f y|) = (F * G) y := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hypos : 0 < y := hy
        simp only [F, G, Pi.mul_apply]
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hypos.le _))]
        have hpow_y : y ^ (-(1 / 2 : ℝ)) * y ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hypos]; norm_num
        have hmul_eq : (|gKern (x * y)| * y ^ (-(1 / 2 : ℝ))) * (|gKern (x * y)| * y ^ (1 / 2 : ℝ) * f y ^ 2) =
            (|gKern (x * y)| * |f y|) ^ 2 := by
          calc
            (|gKern (x * y)| * y ^ (-(1 / 2 : ℝ))) * (|gKern (x * y)| * y ^ (1 / 2 : ℝ) * f y ^ 2)
                = |gKern (x * y)| ^ 2 * (y ^ (-(1 / 2 : ℝ)) * y ^ (1 / 2 : ℝ)) * f y ^ 2 := by ring
            _ = |gKern (x * y)| ^ 2 * 1 * f y ^ 2 := by rw [hpow_y]
            _ = (|gKern (x * y)| * |f y|) ^ 2 := by rw [mul_one, mul_pow, ← sq_abs (f y)]
        rw [hmul_eq, ENNReal.ofReal_pow (by positivity) 2, ← ENNReal.rpow_natCast, Nat.cast_ofNat,
          ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
      have hF_meas : AEMeasurable F muPos :=
        (ENNReal.continuous_ofReal.measurable.comp
          ((measurable_gKern.comp (measurable_const_mul x)).abs.mul
            (measurable_id.pow_const _))).pow_const _ |>.aemeasurable
      have hG_aem : AEMeasurable G muPos := by
        refine AEMeasurable.pow_const (AEMeasurable.ennreal_ofReal ?_) _
        exact (((measurable_gKern.comp (measurable_const_mul x)).abs.mul
          (measurable_id.pow_const _)).aemeasurable).mul
          ((Lp.aestronglyMeasurable f).aemeasurable.pow_const 2)
      have hpq : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq muPos hpq hF_meas hG_aem
      have hF2 : ∀ y, F y ^ (2 : ℝ) = ENNReal.ofReal (|gKern (x * y)| * y ^ (-(1 / 2 : ℝ))) := fun y => by
        dsimp [F]; rw [← ENNReal.rpow_mul]; norm_num
      have hG2 : ∀ y, G y ^ (2 : ℝ) = ENNReal.ofReal (|gKern (x * y)| * y ^ (1 / 2 : ℝ) * f y ^ 2) := fun y => by
        dsimp [G]; rw [← ENNReal.rpow_mul]; norm_num
      simp_rw [hF2, hG2] at hcs
      have h2' : (∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * |f y|) ∂muPos) ^ (2 : ℝ) ≤
          (∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * y ^ (-(1 / 2 : ℝ))) ∂muPos) *
          (∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * y ^ (1 / 2 : ℝ) * f y ^ 2) ∂muPos) := by
        rw [lintegral_congr_ae hFG]
        have hpow := ENNReal.rpow_le_rpow hcs (by norm_num : (0 : ℝ) ≤ 2)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
        exact hpow
      have hsplitC : ENNReal.ofReal (C * x ^ (-(1 / 2 : ℝ))) *
          (∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * y ^ (1 / 2 : ℝ) * f y ^ 2) ∂muPos) =
          ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * x ^ (-(1 / 2 : ℝ)) *
            y ^ (1 / 2 : ℝ) * f y ^ 2) ∂muPos := by
        rw [ENNReal.ofReal_mul hC_nn, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
        congr 1
        ring
      calc
        ENNReal.ofReal (Af f x ^ 2)
            ≤ (∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * |f y|) ∂muPos) ^ (2 : ℝ) := h2
        _ ≤ (∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * y ^ (-(1 / 2 : ℝ))) ∂muPos) *
            (∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * y ^ (1 / 2 : ℝ) * f y ^ 2) ∂muPos) := h2'
        _ = ENNReal.ofReal (C * x ^ (-(1 / 2 : ℝ))) *
            (∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * y ^ (1 / 2 : ℝ) * f y ^ 2) ∂muPos) := by
            rw [hscale hx]
        _ = ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * x ^ (-(1 / 2 : ℝ)) *
            y ^ (1 / 2 : ℝ) * f y ^ 2) ∂muPos := hsplitC
    have hprod_aem : AEMeasurable
        (Function.uncurry fun x y => ENNReal.ofReal (|gKern (x * y)| * x ^ (-(1 / 2 : ℝ)) *
          y ^ (1 / 2 : ℝ) * f y ^ 2)) (muPos.prod muPos) := by
      refine AEMeasurable.ennreal_ofReal ?_
      exact ((((measurable_gKern.comp measurable_mul).abs.mul
        (measurable_fst.pow_const _)).mul (measurable_snd.pow_const _)).aemeasurable).mul
        ((Lp.aestronglyMeasurable f).comp_snd.aemeasurable.pow_const 2)
    have hton : ∫⁻ x, ENNReal.ofReal (Af f x ^ 2) ∂muPos ≤
        ENNReal.ofReal (C ^ 2) * ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂muPos := by
      calc
        ∫⁻ x, ENNReal.ofReal (Af f x ^ 2) ∂muPos
            ≤ ∫⁻ x, ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * x ^ (-(1 / 2 : ℝ)) *
                y ^ (1 / 2 : ℝ) * f y ^ 2) ∂muPos ∂muPos := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
              exact hpt x hx
        _ = ENNReal.ofReal C * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|gKern (x * y)| * x ^ (-(1 / 2 : ℝ)) *
              y ^ (1 / 2 : ℝ) * f y ^ 2) ∂muPos ∂muPos :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal C * ∫⁻ y, ∫⁻ x, ENNReal.ofReal (|gKern (x * y)| * x ^ (-(1 / 2 : ℝ)) *
              y ^ (1 / 2 : ℝ) * f y ^ 2) ∂muPos ∂muPos := by
            rw [MeasureTheory.lintegral_lintegral_swap hprod_aem]
        _ = ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (y ^ (1 / 2 : ℝ) * f y ^ 2) *
              (∫⁻ x, ENNReal.ofReal (|gKern (y * x)| * x ^ (-(1 / 2 : ℝ))) ∂muPos) ∂muPos := by
            congr 1
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
            have hypos : 0 < y := hy
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
            rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _)),
              mul_comm y x]
            congr 1; ring
        _ = ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (C * f y ^ 2) ∂muPos := by
            congr 1
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
            have hypos : 0 < y := hy
            rw [hscale hypos, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hypos.le _) (sq_nonneg _))]
            congr 1
            have hpow : y ^ (1 / 2 : ℝ) * y ^ (-(1 / 2 : ℝ)) = 1 := by
              rw [← Real.rpow_add hypos]; norm_num
            calc
              y ^ (1 / 2 : ℝ) * f y ^ 2 * (C * y ^ (-(1 / 2 : ℝ)))
                  = C * (y ^ (1 / 2 : ℝ) * y ^ (-(1 / 2 : ℝ))) * f y ^ 2 := by ring
              _ = C * f y ^ 2 := by rw [hpow, mul_one]
        _ = ENNReal.ofReal (C ^ 2) * ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂muPos := by
            simp_rw [ENNReal.ofReal_mul hC_nn]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
              ← ENNReal.ofReal_mul hC_nn, sq]
    have hnorm_Af : eLpNorm (Af f) 2 muPos =
        (∫⁻ x, ENNReal.ofReal (Af f x ^ 2) ∂muPos) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    have hnorm_f : eLpNorm f 2 muPos =
        (∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂muPos) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    rw [hnorm_Af, hnorm_f]
    have hr := ENNReal.rpow_le_rpow hton (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_pow hC_nn 2, ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hr
    exact hr
  have hAf_memLp : ∀ f : Lp ℝ 2 muPos, MemLp (Af f) 2 muPos := by
    intro f
    refine ⟨hAf_meas f, ?_⟩
    exact lt_of_le_of_lt (hAf_bound f) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp f).2)
  let T_lin : Lp ℝ 2 muPos →ₗ[ℝ] Lp ℝ 2 muPos :=
    { toFun := fun f => (hAf_memLp f).toLp (Af f)
      map_add' := fun f g => by
        rw [Lp.ext_iff]
        have hf := (hAf_memLp f).coeFn_toLp
        have hg := (hAf_memLp g).coeFn_toLp
        have hfg := (hAf_memLp (f + g)).coeFn_toLp
        have hadd : (↑((hAf_memLp f).toLp (Af f) + (hAf_memLp g).toLp (Af g)) : ℝ → ℝ) =ᵐ[muPos]
            (↑((hAf_memLp f).toLp (Af f)) : ℝ → ℝ) + (↑((hAf_memLp g).toLp (Af g)) : ℝ → ℝ) :=
          Lp.coeFn_add _ _
        have hfg_coe : (↑(f + g) : ℝ → ℝ) =ᵐ[muPos] (↑f : ℝ → ℝ) + (↑g : ℝ → ℝ) := Lp.coeFn_add f g
        filter_upwards [hf, hg, hfg, hadd, ae_restrict_mem measurableSet_Ioi] with x hfx hgx hfgx haddx hx
        rw [hfgx, haddx, Pi.add_apply, hfx, hgx]
        have heq_y : (fun y => besselKernel x y * (f + g) y) =ᵐ[muPos]
            fun y => besselKernel x y * f y + besselKernel x y * g y := by
          filter_upwards [hfg_coe] with y hy
          rw [hy, Pi.add_apply, mul_add]
        change ∫ y, besselKernel x y * (f + g) y ∂muPos =
          (∫ y, besselKernel x y * f y ∂muPos) + ∫ y, besselKernel x y * g y ∂muPos
        rw [integral_congr_ae heq_y, integral_add (hf_int f hx) (hf_int g hx)]
      map_smul' := fun c f => by
        rw [Lp.ext_iff]
        have hf := (hAf_memLp f).coeFn_toLp
        have hcf := (hAf_memLp (c • f)).coeFn_toLp
        have hsmul : (↑(c • (hAf_memLp f).toLp (Af f)) : ℝ → ℝ) =ᵐ[muPos]
            c • (↑((hAf_memLp f).toLp (Af f)) : ℝ → ℝ) := Lp.coeFn_smul c _
        have hcf_coe : (↑(c • f) : ℝ → ℝ) =ᵐ[muPos] c • (↑f : ℝ → ℝ) := Lp.coeFn_smul c f
        filter_upwards [hf, hcf, hsmul, ae_restrict_mem measurableSet_Ioi] with x hfx hcfx hsmulx hx
        simp only [RingHom.id_apply]
        rw [hcfx, hsmulx, Pi.smul_apply, smul_eq_mul, hfx]
        have heq_y : (fun y => besselKernel x y * (c • f) y) =ᵐ[muPos]
            fun y => c * (besselKernel x y * f y) := by
          filter_upwards [hcf_coe] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]
          ring
        dsimp [Af]
        rw [integral_congr_ae heq_y, integral_const_mul] }
  let T : Lp ℝ 2 muPos →L[ℝ] Lp ℝ 2 muPos := LinearMap.mkContinuous T_lin C fun f => by
    rw [Lp.norm_def, Lp.norm_def]
    have hcoe : eLpNorm (↑(T_lin f)) 2 muPos = eLpNorm (Af f) 2 muPos :=
      eLpNorm_congr_ae ((hAf_memLp f).coeFn_toLp)
    rw [hcoe]
    have hb := hAf_bound f
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).2.ne) hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn] at htoReal
    exact htoReal
  refine ⟨T, fun f => ?_⟩
  filter_upwards [(hAf_memLp f).coeFn_toLp, ae_restrict_mem measurableSet_Ioi] with x hxcoe hx
  exact ⟨hf_int f hx, hxcoe⟩
