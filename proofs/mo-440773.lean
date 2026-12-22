import OMAStatements.S_mo_440773

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f hf
  let g : ConnectedComponents X → ℝ := Quotient.lift f fun x y hxy =>
    hf x y (connectedComponent_eq_iff_mem.mp hxy)
  refine (Set.finite_range g).subset ?_
  rintro z ⟨x, rfl⟩
  exact ⟨ConnectedComponents.mk x, rfl⟩
