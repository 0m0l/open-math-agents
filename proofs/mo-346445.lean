import OMAStatements.S_mo_346445

open OMA.S_mo_346445
open MeasureTheory Filter Topology Set Finset
open scoped Interval

namespace OMA.P_mo_346445

lemma radial (f g : ℝ → ℝ) (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, r ^ 2 * f r = g r) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, f ‖x‖) =
      4 * Real.pi * ∫ r in (0 : ℝ)..1, g r := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  have he : (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator (fun x => f ‖x‖) =
      fun x => (Set.Iio (1 : ℝ)).indicator f ‖x‖ := by
    funext x
    simp [Set.indicator, Metric.mem_ball, dist_zero_right]
  rw [he, integral_fun_norm_addHaar volume]
  have hp : 0 ≤ Real.pi * 4 / 3 := by positivity
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub,
    Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal hp, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, show ((3 : ℕ) : ℝ) * (Real.pi * 4 / 3) = 4 * Real.pi by push_cast; ring]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  have he' : (fun r : ℝ => r ^ 2 * (Set.Iio (1 : ℝ)).indicator f r) =
      (Set.Iio (1 : ℝ)).indicator (fun r => r ^ 2 * f r) := by
    funext r
    by_cases hr : r < 1 <;> simp [Set.indicator, hr]
  have hint : Set.Iio (1 : ℝ) ∩ Set.Ioi 0 = Set.Ioo 0 1 := by ext r; simp [and_comm]
  rw [he', integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hint]
  exact setIntegral_congr_fun measurableSet_Ioo h

lemma cosint (m : ℤ) :
    (∫ r in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * r)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  rw [if_neg hm, intervalIntegral.integral_comp_mul_left Real.cos
    (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero)]
  simp [integral_cos, Real.sin_int_mul_pi]

lemma orth (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, w j x * w k x) =
      if j = k then 1 else 0 := by
  let c := Real.sqrt (2 * Real.pi)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hc2 : c ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  change (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
    Real.sin (j * Real.pi * ‖x‖) / (c * ‖x‖) *
      (Real.sin (k * Real.pi * ‖x‖) / (c * ‖x‖))) = _
  rw [radial (fun r => Real.sin (j * Real.pi * r) / (c * r) * (Real.sin (k * Real.pi * r) / (c * r))) (fun r => (Real.cos (((j : ℤ) - k : ℤ) * Real.pi * r) -
      Real.cos (((j : ℤ) + k : ℤ) * Real.pi * r)) / (4 * Real.pi))]
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_sub]
    · rw [cosint, cosint]
      simp only [Int.sub_eq_zero, Nat.cast_inj]
      have hh : (j : ℤ) + k ≠ 0 := by omega
      rw [if_neg hh]
      split_ifs <;> field_simp <;> ring
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  · intro r hr
    push_cast
    have hrs : r ≠ 0 := ne_of_gt hr.1
    have he := Real.two_mul_sin_mul_sin (j * Real.pi * r) (k * Real.pi * r)
    rw [show (j : ℝ) * Real.pi * r - k * Real.pi * r =
      ((j : ℝ) - k) * Real.pi * r by ring,
      show (j : ℝ) * Real.pi * r + k * Real.pi * r =
      ((j : ℝ) + k) * Real.pi * r by ring] at he
    rw [← he]
    field_simp
    rw [hc2]
    ring

lemma coeff (k : ℕ) (hk : k ≠ 0) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, w k x * ‖x‖⁻¹) =
      4 * Real.pi / Real.sqrt (2 * Real.pi) *
        ((1 - Real.cos (k * Real.pi)) / (k * Real.pi)) := by
  have hc : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  change (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
    Real.sin (k * Real.pi * ‖x‖) / (Real.sqrt (2 * Real.pi) * ‖x‖) * ‖x‖⁻¹) = _
  rw [radial (fun r => Real.sin (k * Real.pi * r) / (Real.sqrt (2 * Real.pi) * r) * r⁻¹) (fun r => Real.sin (k * Real.pi * r) / Real.sqrt (2 * Real.pi))]
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_mul_left Real.sin
      (mul_ne_zero (Nat.cast_ne_zero.mpr hk) Real.pi_ne_zero)]
    simp [integral_sin, div_eq_mul_inv]
    ring
  · intro r hr
    have : r ≠ 0 := ne_of_gt hr.1
    field_simp

open Complex in
lemma complexSeries (z : ℂ) (hn : ‖z‖ = 1) (hz : z ≠ 1) (hs : 1 - z ∈ slitPlane) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N, z ^ k / (k : ℂ)) atTop (𝓝 (-log (1 - z))) := by
  have hb (n : ℕ) : ‖∑ i ∈ range n, z ^ (i + 1)‖ ≤ 2 / ‖z - 1‖ := by
    simp_rw [pow_succ, ← sum_mul, geom_sum_eq hz, norm_mul, hn, mul_one, norm_div]
    gcongr
    exact (norm_sub_le _ _).trans (by norm_num [hn])
  have ha : Antitone (fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
    intro a b hab
    apply inv_anti₀ (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr hab) 1
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    convert (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) using 1
    funext n
    simp [Function.comp_apply]
  have hC := ha.cauchySeq_series_mul_of_tendsto_zero_of_bounded ht hb
  have hC' : CauchySeq (fun N : ℕ => ∑ k ∈ range N, z ^ k / (k : ℂ)) := by
    rw [← cauchySeq_shift 1]
    simpa [Finset.sum_range_succ', div_eq_mul_inv, smul_eq_mul, mul_comm] using hC
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hC'
  have hA := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hl
  rw [tendsto_map'_iff] at hA
  have hL : Tendsto (fun r : ℝ => -log (1 - (r : ℂ) * z)) (𝓝[<] 1)
      (𝓝 (-log (1 - z))) := by
    apply Tendsto.neg
    apply Tendsto.clog _ hs
    have hc : Continuous (fun r : ℝ => 1 - (r : ℂ) * z) := by fun_prop
    simpa using (hc.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have he : (fun r : ℝ => ∑' n : ℕ, (z ^ n / (n : ℂ)) * (r : ℂ) ^ n) =ᶠ[𝓝[<] 1]
      fun r => -log (1 - (r : ℂ) * z) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr hr0
    have hnorm : ‖(r : ℂ) * z‖ < 1 := by
      simpa [norm_mul, hn, Real.norm_eq_abs, abs_of_pos (Set.mem_Ioi.mp hr0)] using hr
    rw [← (hasSum_taylorSeries_neg_log hnorm).tsum_eq]
    apply tsum_congr
    intro n
    rw [mul_pow]
    ring
  rw [tendsto_nhds_unique (hA.congr' he) hL] at hl
  exact hl

lemma sineSeries (t : ℝ) (ht : 0 < t) (ht' : t < 2 * Real.pi) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N, Real.sin (k * t) / k) atTop
      (𝓝 ((Real.pi - t) / 2)) := by
  let z := Complex.exp ((t : ℂ) * Complex.I)
  have hn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hr : 0 < 2 * Real.sin (t / 2) := by
    have := Real.sin_pos_of_pos_of_lt_pi (show 0 < t / 2 by linarith) (show t / 2 < Real.pi by linarith)
    positivity
  have he : 1 - z = ((2 * Real.sin (t / 2) : ℝ) : ℂ) *
      (↑(Real.cos (t / 2 - Real.pi / 2)) + ↑(Real.sin (t / 2 - Real.pi / 2)) * Complex.I) := by
    have hcos := Real.cos_two_mul_eq_one_sub (t / 2)
    have hsin := Real.sin_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at hcos hsin
    apply Complex.ext <;>
      simp only [z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_sub, Real.sin_sub,
        Real.cos_pi_div_two, Real.sin_pi_div_two, hcos, hsin] <;> ring
  have harg : (1 - z).arg = t / 2 - Real.pi / 2 := by
    rw [he, Complex.ofReal_cos, Complex.ofReal_sin, Complex.arg_mul_cos_add_sin_mul_I hr]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : 1 - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg, harg]
    refine ⟨by linarith [Real.pi_pos], ?_⟩
    rw [he]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (by
      rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]; exact Complex.exp_ne_zero _)
  have hz : z ≠ 1 := by
    intro h
    exact (Complex.slitPlane_ne_zero hs) (by simp [h])
  have H := (Complex.continuous_im.tendsto _).comp (complexSeries z hn hz hs)
  convert H using 1
  · funext N
    simp only [Function.comp_apply, Complex.im_sum, Complex.div_natCast_im]
    apply sum_congr rfl
    intro k hk
    rw [show z ^ k = Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) by
      simp [z, ← Complex.exp_nat_mul, mul_assoc], Complex.exp_ofReal_mul_I_im]
  · simp [Complex.log_im, harg]
    ring

end OMA.P_mo_346445

open OMA.P_mo_346445

theorem OMA.solution : type_of% @OMA.S_mo_346445.main := by
  constructor
  · intro j k hj hk
    exact orth j k hj hk
  · intro x hx hx'
    let t := Real.pi * ‖x‖
    have ht : 0 < t := by dsimp [t]; positivity
    have ht' : t < Real.pi := by dsimp [t]; nlinarith [Real.pi_pos]
    have h := (sineSeries t ht (by linarith [Real.pi_pos])).sub
      (sineSeries (t + Real.pi) (by positivity) (by linarith))
    have H := (h.const_mul (2 / (Real.pi * ‖x‖))).comp (tendsto_add_atTop_nat 1)
    convert H using 1
    · funext N
      simp only [Function.comp_apply, ← sum_sub_distrib, mul_sum]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, div_zero, sub_self, mul_zero, add_zero]
      rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext k; simp,
        Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      apply sum_congr rfl
      intro k hk
      rw [coeff _ (by omega)]
      unfold w
      push_cast
      simp only [add_comm (1 : ℝ)]
      have hc := Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity)
      have hs := Real.sin_add ((k + 1 : ℝ) * t) ((k + 1 : ℝ) * Real.pi)
      rw [← mul_add] at hs
      rw [show (k + 1 : ℝ) * Real.pi * ‖x‖ = (k + 1 : ℝ) * t by dsimp [t]; ring,
        hs]
      have hz : Real.sin ((k + 1 : ℝ) * Real.pi) = 0 := by exact_mod_cast Real.sin_nat_mul_pi (k + 1)
      rw [hz, mul_zero, add_zero]
      field_simp
      rw [show Real.pi * 2 = 2 * Real.pi by ring, hc]
      ring
    · congr 1
      field_simp [Real.pi_ne_zero, ne_of_gt hx]
      ring
