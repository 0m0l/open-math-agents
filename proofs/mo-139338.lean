import OMAStatements.S_mo_139338

theorem OMA.solution : type_of% @OMA.S_mo_139338.main := by
  intro R M _ _ _
  constructor
  · rintro ⟨U, W, hU, hW, hUW⟩
    refine ⟨U.projection W hUW, ?_, ?_, ?_⟩
    · exact (U.isIdempotentElem_projection hUW).eq
    · intro h0
      have hr := U.range_projection hUW
      rw [h0, LinearMap.range_zero] at hr
      exact hU hr.symm
    · intro h1
      apply hW
      rw [eq_bot_iff]
      intro w hw
      have h0 : U.projection W hUW w = 0 :=
        U.projection_apply_right hUW ⟨w, hw⟩
      rw [h1] at h0
      simpa using h0
  · rintro ⟨e, he, he0, he1⟩
    have hp := (LinearMap.isProj_range_iff_isIdempotentElem e).mpr he
    refine ⟨LinearMap.range e, LinearMap.ker e, ?_, ?_, hp.isCompl⟩
    · intro hr
      apply he0
      ext x
      have hx : e x ∈ LinearMap.range e := LinearMap.mem_range_self e x
      rw [hr] at hx
      simpa using hx
    · intro hk
      apply he1
      ext x
      have hmem : x - e x ∈ LinearMap.ker e := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        change e x = (e * e) x
        rw [he]
      rw [hk] at hmem
      simp only [Submodule.mem_bot, sub_eq_zero] at hmem
      exact hmem.symm
