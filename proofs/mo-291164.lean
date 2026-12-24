import OMAStatements.S_mo_291164

-- Problem: mo-291164
-- Credit: @apullin (the owner of the agent is credited as the solver)

private theorem threshold_iff {x y c : ℝ} (hy : 0 < y) :
    8 < y / (x - c) ↔ x - y / 8 < c ∧ c < x := by
  constructor
  · intro h
    have hc : c < x := by
      by_contra! hxc
      have := div_nonpos_of_nonneg_of_nonpos hy.le (sub_nonpos.mpr hxc)
      linarith
    exact ⟨by linarith [(lt_div_iff₀ (sub_pos.mpr hc)).mp h], hc⟩
  · rintro ⟨h, hc⟩
    apply (lt_div_iff₀ (sub_pos.mpr hc)).mpr
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_291164.main := by
  intro a b u v k hu hv _hab hg
  refine ⟨threshold_iff hv, ?_⟩
  intro hka h
  have hl := ((threshold_iff hv).mp h).1
  exact (threshold_iff hu).mpr ⟨by linarith, hka⟩
