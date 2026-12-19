import OMAStatements.S_mo_316055
import Mathlib

open MeasureTheory Filter Real

theorem OMA.solution : type_of% @OMA.S_mo_316055.main := by
  intro f g M B c₀ c hc₀ hc hfm hfc hfb hgm hgl hgt hMc hM0 hMm hMi
  have sc (a u : ℝ) (ha : 0 ≤ a) : M (-a * u ^ 2) = M (-(√a * u) ^ 2) := by
    rw [mul_pow, sq_sqrt ha]; ring_nf
  have e (l u : ℝ) (hl : 0 < l) : l * ((√l)⁻¹ * u) ^ 2 = u ^ 2 := by
    rw [mul_pow, inv_pow, sq_sqrt hl.le]; field_simp
  rw [show f 0 / √c * ∫ u, M (-u ^ 2) = ∫ u, f 0 * M (-c * u ^ 2) by
    rw [integral_const_mul]; simp_rw [sc c _ hc.le]
    rw [Measure.integral_comp_mul_left (fun v => M (-v ^ 2)), abs_of_pos (inv_pos.2 (sqrt_pos.2 hc)),
      smul_eq_mul]; ring]
  refine Tendsto.congr' ((eventually_gt_atTop 0).mono fun l hl => by
    rw [Measure.integral_comp_mul_left (fun x => f x * M (l * g x)) (√l)⁻¹, inv_inv,
      abs_of_pos (sqrt_pos.2 hl), smul_eq_mul]) (tendsto_integral_filter_of_dominated_convergence
    (fun u => B * M (-c₀ * u ^ 2)) (.of_forall fun _ => Measurable.aestronglyMeasurable
      (by fun_prop)) ((eventually_gt_atTop 0).mono fun l hl => .of_forall fun u => ?_)
    (by simp_rw [sc c₀ _ hc₀.le]; exact (hMi.comp_mul_left' (sqrt_ne_zero'.2 hc₀)).const_mul B) ?_)
  · rw [norm_mul, norm_of_nonneg (hM0 _)]
    refine mul_le_mul (hfb _) (hMm _ _ ?_ (by nlinarith [sq_nonneg u])) (hM0 _)
      ((abs_nonneg _).trans (hfb 0))
    nlinarith [mul_le_mul_of_nonneg_left (hgl ((√l)⁻¹ * u)) hl.le, e l u hl]
  · filter_upwards [Measure.ae_ne volume 0] with u hu
    have h0 : Tendsto (fun l => (√l)⁻¹ * u) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).mul_const u
    refine (hfc.tendsto.comp h0).mul (hMc.continuousAt.tendsto.comp ?_)
    rw [show -c * u ^ 2 = u ^ 2 * -c by ring]
    refine ((hgt.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0
      ((eventually_gt_atTop 0).mono fun l hl => mul_ne_zero (inv_ne_zero (sqrt_ne_zero'.2 hl)) hu))).const_mul
      (u ^ 2)).congr' ((eventually_gt_atTop 0).mono fun l hl => ?_)
    simp only [Function.comp]
    rw [← e l u hl]; field_simp
