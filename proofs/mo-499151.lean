import OMAStatements.S_mo_499151

open OMA.S_mo_499151

theorem OMA.solution : type_of% @OMA.S_mo_499151.main := by
  intro π K0t Wh0 Space Moduli _ _ _ Comp D
  refine ⟨D.vanishes_iff, D.realizes, fun a => ?_⟩
  obtain ⟨e⟩ := D.compEquiv a 0
  exact ⟨e.trans D.identityModuliEquiv⟩
