import OMAStatements.S_mo_446712

open OMA.S_mo_446712

theorem OMA.solution : type_of% @OMA.S_mo_446712.main := by
  intro R _ W _ _ V C _ h
  have htop : (⊤ : Submodule R V) ≤ C.comap V.subtype := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top R V]
    refine sSup_le fun S hS => ?_
    haveI : IsSimpleModule R S := hS
    have hsimp : IsSimpleModule R (S.map V.subtype) :=
      (Submodule.equivMapOfInjective V.subtype V.injective_subtype S).isSimpleModule_iff.mp hS
    exact Submodule.map_le_iff_le_comap.mp (h _ (Submodule.map_subtype_le V S) hsimp)
  intro x hx
  exact htop (show (⟨x, hx⟩ : V) ∈ ⊤ from trivial)
