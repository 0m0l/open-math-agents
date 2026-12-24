import OMAStatements.S_mo_293429
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_293429.main := by
  intro α t hα ht hint
  have h1 := hint.mono_set (Set.Iio_subset_Iio (show (-1 : ℝ) ≤ t by linarith))
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding] at h1
  simp only [Function.comp_def, Set.neg_preimage, Set.neg_Iio, neg_neg] at h1
  have h2 : IntegrableOn (fun x : ℝ => x ^ (2 * α)) (Set.Ioi 1) := by
    refine Integrable.mono' h1 ((measurable_id.pow_const _).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun x hx => ?_))
    have hx1 : 1 < x := hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have hm : max x 0 = x := max_eq_left (by linarith)
    simp only [sub_neg_eq_add, hm]
    have ha : 0 ≤ (t + x) ^ α := Real.rpow_nonneg (by linarith) _
    have hb : x ^ (2 * α) = (x ^ α) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_two]
    rw [hb]
    nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ x by linarith) α]
  have := (integrableOn_Ioi_rpow_iff (show (0 : ℝ) < 1 by norm_num)).1 h2
  linarith
