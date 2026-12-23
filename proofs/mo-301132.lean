import OMAStatements.S_mo_301132

theorem OMA.solution : type_of% @OMA.S_mo_301132.main := by
  intro E M P _ _ _ _ _ _ _ _ _ c x hc
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    have heq : Filter.EventuallyEq (nhds x) c (fun _ => m) := hm
    rw [heq.fderiv_eq, fderiv_const_apply]
    simp
  · rw [fderiv_id]
    exact LinearMap.range_id
  · intro g p hg hp
    subst x
    rw [fderiv_comp p hc hg]
    exact LinearMap.range_comp _ _
