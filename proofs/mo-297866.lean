import OMAStatements.S_mo_297866
import Mathlib

open MeasureTheory
open scoped ENNReal

private lemma firstBound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) (C : ℝ≥0∞) (h : ∫⁻ w, ‖f w‖ₑ ^ 2 ∂P ≤ C) : ∫⁻ w, ‖f w‖ₑ ∂P ≤ 1 + C := by
  calc
    _ ≤ ∫⁻ w, 1 + ‖f w‖ₑ ^ 2 ∂P := lintegral_mono fun w => by
      by_cases hw : ‖f w‖ₑ ≤ 1
      · exact hw.trans (le_self_add)
      · have hh := le_mul_of_one_le_right (zero_le : 0 ≤ ‖f w‖ₑ) (le_of_not_ge hw)
        rw [← pow_two] at hh
        exact hh.trans le_add_self
    _ = 1 + ∫⁻ w, ‖f w‖ₑ ^ 2 ∂P := by rw [lintegral_add_left measurable_const]; simp
    _ ≤ 1 + C := add_le_add_right h 1

theorem OMA.solution : type_of% @OMA.S_mo_297866.main := by
  intro Ω _ P _ X hX ⟨C,hC,h⟩ T
  let μ := volume.restrict (Set.Icc (-T) T)
  have hm : Measurable (Function.uncurry (fun (w : Ω) (t : ℝ) => ‖X (t,w)‖ₑ)) := hX.enorm.comp measurable_swap
  have hb : (∫⁻ w, ∫⁻ t, ‖X (t,w)‖ₑ ∂μ ∂P) < ∞ := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    apply lt_of_le_of_lt (lintegral_mono fun t => firstBound P _ C (h t))
    rw [lintegral_const]
    apply ENNReal.mul_lt_top
    · simpa using hC
    · simpa [μ] using (isCompact_Icc.measure_lt_top (μ := volume) : volume (Set.Icc (-T) T) < ∞)
  filter_upwards [ae_lt_top (hm.lintegral_prod_right (ν := μ)) hb.ne] with w hw
  exact (integrable_indicator_iff measurableSet_Icc).2 ⟨(hX.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, hw⟩
