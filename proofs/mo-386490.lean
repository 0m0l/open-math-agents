import OMAStatements.S_mo_386490
import Mathlib

open MeasureTheory OMA.S_mo_386490 in
theorem OMA.solution : type_of% @OMA.S_mo_386490.main := by
  intro p hp
  have hp0 : 0 < p := by linarith
  refine ⟨Measure.dirac 0, Measure.dirac (1 / 2), fun x => -min |x| 1, inferInstance,
    inferInstance, ?_, ?_, ?_, ?_⟩
  · intro x y
    have h1 : |(-min |x| 1) - (-min |y| 1)| ≤ |x - y| := by
      rw [show (-min |x| 1) - (-min |y| 1) = -(min |x| 1 - min |y| 1) by ring, abs_neg]
      calc |min |x| 1 - min |y| 1| ≤ max |(|x| - |y|)| |(1 : ℝ) - 1| := abs_min_sub_min_le_max _ _ _ _
        _ ≤ |x - y| := by
          rw [sub_self, abs_zero]
          exact max_le (abs_abs_sub_abs_le_abs_sub x y) (abs_nonneg _)
    have h2 : |(-min |x| 1) - (-min |y| 1)| ≤ 1 := by
      have a1 : 0 ≤ min |x| 1 := le_min (abs_nonneg _) zero_le_one
      have a2 : min |x| 1 ≤ 1 := min_le_right _ _
      have b1 : 0 ≤ min |y| 1 := le_min (abs_nonneg _) zero_le_one
      have b2 : min |y| 1 ≤ 1 := min_le_right _ _
      rw [abs_le]
      constructor <;> linarith
    rw [Real.dist_eq]
    rcases le_or_gt 1 |x - y| with h | h
    · exact h2.trans (Real.one_le_rpow h (by positivity))
    · exact h1.trans (Real.self_le_rpow_of_le_one (abs_nonneg _) h.le
        (by rw [div_le_one hp0]; linarith))
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)
  · rw [integral_dirac, integral_dirac]
    have hW : WpPow p (Measure.dirac 0) (Measure.dirac (1 / 2)) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := by
      unfold WpPow
      refine (iInf_le _ (Measure.dirac ((0 : ℝ), (1 / 2 : ℝ)))).trans ?_
      refine (iInf_le _ ⟨?_, ?_⟩).trans ?_
      · rw [lintegral_dirac]
        simp [Real.dist_eq, abs_of_pos]
      · first
          | exact Measure.map_dirac' measurable_fst _
          | simp [Measure.map_dirac' measurable_fst]
          | simp [Measure.map_dirac, measurable_fst]
      · first
          | exact Measure.map_dirac' measurable_snd _
          | simp [Measure.map_dirac' measurable_snd]
          | simp [Measure.map_dirac, measurable_snd]
    refine lt_of_le_of_lt hW ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have : (1 / 2 : ℝ) ^ p < (1 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp
    rw [Real.rpow_one] at this
    norm_num at this ⊢
    linarith
