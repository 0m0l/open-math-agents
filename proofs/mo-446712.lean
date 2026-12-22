import OMAStatements.S_mo_446712

theorem OMA.solution : type_of% @OMA.S_mo_446712.main := by
  intro R _ W _ _ V C _ hsimple
  -- It suffices to show that `C.comap V.subtype = ⊤` in `Submodule R V`.
  have htop : C.comap V.subtype = ⊤ := by
    rw [eq_top_iff, ← sSup_atoms_eq_top]
    refine sSup_le ?_
    rintro a ha
    have hsimple_a : IsSimpleModule R a := isSimpleModule_iff_isAtom.mpr ha
    have heq : a ≃ₗ[R] (a.map V.subtype) :=
      Submodule.equivMapOfInjective V.subtype V.injective_subtype a
    have hsimple_map : IsSimpleModule R (a.map V.subtype) :=
      heq.isSimpleModule_iff.mp hsimple_a
    have hle_V : a.map V.subtype ≤ V := by
      rintro x ⟨y, _, rfl⟩
      exact y.2
    have hle_C : a.map V.subtype ≤ C := hsimple (a.map V.subtype) hle_V hsimple_map
    exact Submodule.map_le_iff_le_comap.mp hle_C
  intro x hx
  have hx' : (⟨x, hx⟩ : V) ∈ C.comap V.subtype := by
    rw [htop]
    trivial
  exact hx'
