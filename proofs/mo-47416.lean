import OMAStatements.S_mo_47416

theorem OMA.solution : type_of% @OMA.S_mo_47416.main := by
  intro M _ _ x p
  ext t
  have h := (isPreconnected_univ (α := unitInterval)).constant (f := p) p.continuous.continuousOn
    (Set.mem_univ t) (Set.mem_univ 0)
  simp only [Path.refl_apply]
  rw [h, p.source]
