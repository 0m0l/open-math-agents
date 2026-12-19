import OMAStatements.S_mo_271268
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_271268.main := by
  intro h
  set g : ℝ → ℝ := fun x => if x = 0 then 1 else |x| with hg
  have hae : (fun x : ℝ => |x|) =ᵐ[volume.restrict (Icc (-1:ℝ) 1)] g := by
    have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      have : volume ({0} : Set ℝ) = 0 := measure_singleton 0
      exact compl_mem_ae_iff.mpr this
    filter_upwards [ae_restrict_of_ae h0] with x hx
    simp [hg, hx]
  have hgi : IntegrableOn g (Icc (-1:ℝ) 1) :=
    (continuous_abs.integrableOn_Icc).congr hae
  have hgint : ∫ x in Icc (-1:ℝ) 1, g x = 1 := by
    rw [← integral_congr_ae hae, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hc : Continuous (fun x : ℝ => |x|) := continuous_abs
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have e1 : ∫ x in (-1:ℝ)..0, |x| = ∫ x in (-1:ℝ)..0, -x := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [uIcc_of_le (by norm_num)] at hx
      exact abs_of_nonpos hx.2
    have e2 : ∫ x in (0:ℝ)..1, |x| = ∫ x in (0:ℝ)..1, x := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [uIcc_of_le (by norm_num)] at hx
      exact abs_of_nonneg hx.1
    rw [e1, e2, intervalIntegral.integral_neg, integral_id, integral_id]
    norm_num
  have hfi : IntegrableOn (fun _ : ℝ => (1/2:ℝ)) (Icc (-1:ℝ) 1) := continuous_const.integrableOn_Icc
  have hfint : ∫ x in Icc (-1:ℝ) 1, (fun _ : ℝ => (1/2:ℝ)) x = 1 := by
    simp [setIntegral_const]
    norm_num
  have hq := h (fun _ => 1/2) g (fun x _ => by norm_num) (fun x _ => by
      simp only [hg]; split_ifs with h0
      · norm_num
      · exact abs_pos.mpr h0) hfi hgi hfint hgint
  have h2 : IntegrableOn (fun x : ℝ => x ^ (-1:ℝ)) (Ioo 0 1) := by
    have := (hq.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num : (-1:ℝ) ≤ 0) (le_refl (1:ℝ))))).const_mul 2
    refine IntegrableOn.congr_fun (f := fun x => 2 * (1/2 / g x)) this (fun x hx => ?_) measurableSet_Ioo
    simp only [hg, if_neg hx.1.ne', abs_of_pos hx.1, Real.rpow_neg_one]
    field_simp
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp h2
  norm_num at this
