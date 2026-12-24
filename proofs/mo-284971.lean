import OMAStatements.S_mo_284971

/-!
Source: https://mathoverflow.net/questions/284971
Credit: @Kay0k1

Topological criterion on moduli spaces: a continuous surjective restriction from compact to Hausdorff admits a continuous left inverse exactly under uniqueness of extension. No SW boundary existence asserted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284971.main := by
  intro X Y _ _ _ _ r hr hs
  constructor
  · rintro ⟨e, _, he⟩
    exact he.injective
  · intro hi
    let f := Equiv.ofBijective r ⟨hi, hs⟩
    let g := f.toHomeomorphOfContinuousClosed hr hr.isClosedMap
    exact ⟨g.symm, g.symm.continuous, g.symm_apply_apply⟩
