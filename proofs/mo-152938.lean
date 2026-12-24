import OMAStatements.S_mo_152938
import Mathlib
-- Credit: @pankajarm

namespace OMA.P152938
open MeasureTheory Set
open scoped ENNReal

theorem infinite_part : (∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖(fun y : ℝ => y⁻¹) y‖) = ∞ := by
  have hni : ¬ IntegrableOn (fun y : ℝ => y⁻¹) (Ioo (0 : ℝ) 1) := by
    intro h
    have h2 : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) := by
      refine h.congr_fun (fun y hy => ?_) measurableSet_Ioo
      simp [Real.rpow_neg_one]
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h2
    norm_num at h2
  by_contra hne
  apply hni
  refine ⟨(measurable_inv.aestronglyMeasurable), ?_⟩
  unfold HasFiniteIntegral
  simp only [← ofReal_norm]
  exact lt_top_iff_ne_top.2 hne

theorem local_part (H : ℝ) (hH : 0 < H) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ →
      (∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal ‖(fun y : ℝ => y⁻¹) y‖) < ENNReal.ofReal H := by
  have hx0 : 0 < x := hx.1
  refine ⟨min (x / 2) (H * x / 8), by positivity, fun r hr hrδ => ?_⟩
  have hr1 : r < x / 2 := lt_of_lt_of_le hrδ (min_le_left _ _)
  have hr2 : r < H * x / 8 := lt_of_lt_of_le hrδ (min_le_right _ _)
  calc (∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal ‖(fun y : ℝ => y⁻¹) y‖)
      ≤ ∫⁻ y in Metric.ball x r ∩ Ioo 0 1, ENNReal.ofReal (2 / x) := by
        apply setLIntegral_mono measurable_const
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        have hy1 : |y - x| < r := by simpa [Real.dist_eq] using hy.1
        have hyx : x / 2 < y := by
          have := (abs_lt.1 hy1).1; linarith
        have hypos : 0 < y := by linarith
        simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hypos]
        rw [inv_le_comm₀ hypos (by positivity)]
        rw [inv_div]; linarith
    _ = ENNReal.ofReal (2 / x) * volume (Metric.ball x r ∩ Ioo 0 1) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (2 / x) * ENNReal.ofReal (2 * r) := by
        gcongr
        calc volume (Metric.ball x r ∩ Ioo 0 1) ≤ volume (Metric.ball x r) :=
              measure_mono inter_subset_left
          _ = ENNReal.ofReal (2 * r) := Real.volume_ball x r
    _ = ENNReal.ofReal (2 / x * (2 * r)) := by
        exact (ENNReal.ofReal_mul (by positivity)).symm
    _ < ENNReal.ofReal H := by
        rw [ENNReal.ofReal_lt_ofReal_iff hH]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hx0]
        nlinarith

end OMA.P152938

theorem OMA.solution : type_of% @OMA.S_mo_152938.main :=
  ⟨fun y => y⁻¹, (contDiffOn_inv (𝕜 := ℝ)).mono (fun y hy => ne_of_gt hy.1),
    by simp [Real.volume_Ioo], OMA.P152938.local_part, OMA.P152938.infinite_part⟩
