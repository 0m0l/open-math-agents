import OMAStatements.S_mo_264623

open Metric OMA.S_mo_264623

theorem OMA.solution : type_of% @OMA.S_mo_264623.main := by
  intro r hr hr₁ u hu hur
  constructor
  · have he : localFiber 0 u r = ball 0 (min r (Real.sqrt r * ‖u‖)) := by
      ext z
      simp only [localFiber, Set.mem_setOf_eq, sub_zero, norm_pow, norm_div,
        mem_ball, dist_zero_right, lt_min_iff]
      rw [← div_lt_iff₀ (norm_pos_iff.mpr hu), Real.lt_sqrt
        (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine ⟨⟨0, by simp [localFiber, hr]⟩, ?_⟩
    rw [he]
    exact isPreconnected_ball
  · intro h
    have hm : -u ∈ localFiber 1 u r := by
      simp [localFiber, neg_div, div_self hu, hur, hr]
    have hp : u ∈ localFiber 1 u r := by
      simp [localFiber, div_self hu, hur, hr]
    have hc : Continuous (fun z : ℂ => (z/u).re) :=
      Complex.continuous_re.comp (continuous_id.div_const u)
    obtain ⟨z, hz, he⟩ := h.intermediate_value hm hp hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (-u/u).re (u/u).re by simp [neg_div, div_self hu])
    change (z/u).re = 0 at he
    have hlt := (Complex.abs_re_le_norm ((z/u)^2 - 1)).trans_lt (hz.2.trans_le hr₁)
    rw [abs_lt, Complex.sub_re, pow_two, Complex.mul_re, he, Complex.one_re] at hlt
    nlinarith [hlt.1, sq_nonneg (z/u).im]
