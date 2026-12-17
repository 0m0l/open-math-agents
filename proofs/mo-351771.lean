import OMAStatements.S_mo_351771
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_351771.main := by
  rintro ⟨A, hA, hb⟩
  have hU := (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp : (0:ℂ) ∈ {z : ℂ | ‖z‖ < 1})
  have h2 : Tendsto (fun z : ℂ => Real.log (‖z‖ ^ 2)) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_norm.pow 2).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with z hz; exact pow_pos (norm_pos_iff.2 hz) 2))
  obtain ⟨z, h3, h4, h5, h6⟩ := ((((hA.continuousAt hU).eventually (eventually_gt_nhds
    (sub_one_lt (A 0)))).filter_mono nhdsWithin_le_nhds).and ((h2.eventually_lt_atBot (A 0 - 1)).and
    ((Eventually.filter_mono nhdsWithin_le_nhds hU).and self_mem_nhdsWithin))).exists
  linarith [hb z h5 h6]
