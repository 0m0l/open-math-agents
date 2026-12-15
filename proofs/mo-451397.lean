import OMAStatements.S_mo_451397
import Mathlib

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_451397.main := by
  refine ⟨Real.pi, 1, Real.sin, Real.pi_pos, one_pos, Real.contDiff_sin, Real.sin_zero, Real.sin_pi,
    ⟨Real.pi/2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by simp⟩, ?_, ?_⟩
  · intro x _
    simp [Real.deriv_sin, Real.deriv_cos']
  · intro α hα hint
    by_contra hα1
    push Not at hα1
    have h1 : IntegrableOn (fun x : ℝ => |Real.sin x| ^ (-α)) (Ioo 0 1) volume :=
      hint.mono_set (Ioo_subset_Ioo_right (by linarith [Real.pi_gt_three]))
    have h2 : IntegrableOn (fun x : ℝ => x ^ (-α)) (Ioo 0 1) volume := by
      refine Integrable.mono' h1 ?_ ?_
      · exact (ContinuousOn.rpow_const continuousOn_id (fun x hx => Or.inl (ne_of_gt hx.1))).aestronglyMeasurable measurableSet_Ioo
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx => ?_)
        have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_gt_three])
        have hsx : Real.sin x ≤ x := Real.sin_le hx.1.le
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1.le _), abs_of_pos hs]
        exact Real.rpow_le_rpow_of_nonpos hs hsx (by linarith)
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp h2
    linarith
