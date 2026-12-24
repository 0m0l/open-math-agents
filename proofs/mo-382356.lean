import OMAStatements.S_mo_382356
import Mathlib.Tactic

open MeasureTheory Real Set
open OMA.S_mo_382356

private theorem deriv_time (t x : ℝ) :
    deriv (fun s => standing s x) t = cos t * sin x :=
  ((Real.hasDerivAt_sin t).mul_const (sin x)).deriv

private theorem deriv_space (t x : ℝ) :
    deriv (standing t) x = sin t * cos x :=
  ((Real.hasDerivAt_sin x).const_mul (sin t)).deriv

private theorem time_weight_continuous (δ : ℝ) : Continuous (timeWeight δ) := by
  unfold timeWeight
  have hbase : Continuous (fun t : ℝ => 1 + t ^ 2) := continuous_const.add (continuous_id.pow 2)
  exact hbase.rpow_const (fun t => Or.inl (ne_of_gt (by positivity : 0 < 1 + t ^ 2)))

private theorem energy_formula (t : ℝ) :
    sliceEnergy standing t = (π / 2) * (1 + sin t ^ 2) := by
  unfold sliceEnergy
  calc
    (∫ x in (0 : ℝ)..π, standing t x ^ 2 + (deriv (fun s => standing s x) t) ^ 2
      + (deriv (standing t) x) ^ 2) =
        ∫ x in (0 : ℝ)..π, sin x ^ 2 + sin t ^ 2 * cos x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x _
      change standing t x ^ 2 + (deriv (fun s => standing s x) t) ^ 2 +
        (deriv (standing t) x) ^ 2 = sin x ^ 2 + sin t ^ 2 * cos x ^ 2
      rw [deriv_time, deriv_space]
      unfold standing
      calc
        (sin t * sin x) ^ 2 + (cos t * sin x) ^ 2 + (sin t * cos x) ^ 2 =
            (sin t ^ 2 + cos t ^ 2) * sin x ^ 2 + sin t ^ 2 * cos x ^ 2 := by ring
        _ = _ := by rw [sin_sq_add_cos_sq, one_mul]
    _ = _ := by
      have hsin : IntervalIntegrable (fun x : ℝ => sin x ^ 2) volume 0 π :=
        (continuous_sin.pow 2).intervalIntegrable 0 π
      have hcos : IntervalIntegrable (fun x : ℝ => sin t ^ 2 * cos x ^ 2) volume 0 π :=
        (continuous_const.mul (continuous_cos.pow 2)).intervalIntegrable 0 π
      rw [intervalIntegral.integral_add hsin hcos, intervalIntegral.integral_const_mul,
        integral_sin_sq, integral_cos_sq]
      simp
      ring

private theorem weight_integrable_iff (δ : ℝ) :
    IntegrableOn (timeWeight δ) (Ioi 0) ↔ δ < -(1 / 2) := by
  constructor
  · intro h
    by_contra! hδ
    let c : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    have hc : 0 < c := by dsimp [c]; positivity
    have ht : Integrable (timeWeight δ) (volume.restrict (Ioi 1)) := h.mono_set (Ioi_subset_Ioi zero_le_one)
    have hj : Integrable (fun t : ℝ => c * t ^ (-1 : ℝ)) (volume.restrict (Ioi 1)) := by
      apply ht.mono'
      · exact (by fun_prop : Measurable (fun t : ℝ => c * t ^ (-1 : ℝ))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht1
        have ht0 : 0 < t := zero_lt_one.trans ht1
        have ht1' : 1 < t := ht1
        rw [Real.norm_of_nonneg (mul_nonneg hc.le (rpow_nonneg ht0.le _))]
        calc
          c * t ^ (-1 : ℝ) = (2 * t ^ 2) ^ (-(1 / 2 : ℝ)) := by
            rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg t)]
            congr 1
            rw [← rpow_natCast t 2, ← rpow_mul ht0.le]
            norm_num
          _ ≤ (1 + t ^ 2) ^ (-(1 / 2 : ℝ)) :=
            rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg (t - 1)]) (by norm_num)
          _ ≤ timeWeight δ t := rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg t]) hδ
    have hj' : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi 1) := by
      have hinv := hj.const_mul c⁻¹
      change Integrable (fun t : ℝ => t ^ (-1 : ℝ)) (volume.restrict (Ioi 1))
      simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hinv
    exact (lt_irrefl (-1 : ℝ)) ((integrableOn_Ioi_rpow_iff zero_lt_one).mp hj')
  · intro hδ
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
    refine ⟨((time_weight_continuous δ).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self, ?_⟩
    have hr : IntegrableOn (fun t : ℝ => t ^ (2 * δ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hr.mono' (time_weight_continuous δ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := zero_lt_one.trans ht
    have ht0 : 0 ≤ t := htpos.le
    have hnonneg : 0 ≤ timeWeight δ t := rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hnonneg]
    calc
      timeWeight δ t ≤ (t ^ 2) ^ δ :=
        rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = t ^ (2 * δ) := by rw [← rpow_natCast t 2, ← rpow_mul ht0]; norm_num

theorem OMA.solution : type_of% @OMA.S_mo_382356.main := by
  refine ⟨?_, fun t => by simp [standing], by simp [standing], energy_formula, ?_⟩
  · intro t x
    have ht : (fun s => deriv (fun r => standing r x) s) = fun s => cos s * sin x :=
      funext (fun s => deriv_time s x)
    have hx : (fun z => deriv (standing t) z) = fun z => sin t * cos z :=
      funext (deriv_space t)
    rw [waveOp, ht, hx, ((Real.hasDerivAt_cos t).mul_const _).deriv,
      ((Real.hasDerivAt_cos x).const_mul _).deriv]
    ring
  · intro δ
    simp_rw [energy_formula]
    rw [← weight_integrable_iff δ]
    have hE (t : ℝ) : 0 ≤ (π / 2) * (1 + sin t ^ 2) := by positivity
    have hweight (t : ℝ) : 0 ≤ timeWeight δ t := rpow_nonneg (by positivity) _
    constructor
    · intro h
      have hmajor := h.const_mul (2 / π)
      refine hmajor.mono' (time_weight_continuous δ).aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (hweight t)]
      have hid : (2 / π) * (timeWeight δ t * (π / 2 * (1 + sin t ^ 2))) =
          timeWeight δ t * (1 + sin t ^ 2) := by
        field_simp [Real.pi_ne_zero]
      change timeWeight δ t ≤ (2 / π) * (timeWeight δ t * (π / 2 * (1 + sin t ^ 2)))
      rw [hid]
      exact le_mul_of_one_le_right (hweight t) (le_add_of_nonneg_right (sq_nonneg _))
    · intro h
      have hmajor := h.const_mul π
      refine hmajor.mono' ?_ ?_
      · apply Continuous.aestronglyMeasurable
        exact (time_weight_continuous δ).mul
          (continuous_const.mul (continuous_const.add (continuous_sin.pow 2)))
      · filter_upwards with t
        rw [Real.norm_of_nonneg (mul_nonneg (hweight t) (hE t))]
        rw [mul_comm π]
        apply mul_le_mul_of_nonneg_left _ (hweight t)
        have hs : sin t ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]
        nlinarith [pi_pos, mul_nonneg pi_pos.le (sub_nonneg.mpr hs)]
