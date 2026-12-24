import OMAStatements.S_mo_114717

theorem OMA.solution : type_of% @OMA.S_mo_114717.main := by
  intro E F _ _ _ _ _ h hh
  have hc := (LinearMap.ker h).isCompl_orthogonal
  have hb : Function.Bijective (h.domRestrict (LinearMap.ker h)ᗮ) :=
    ⟨LinearMap.injective_domRestrict_iff.mpr hc.symm.disjoint,
      (LinearMap.surjective_domRestrict_iff hh).mpr hc.symm.codisjoint⟩
  let e := LinearEquiv.ofBijective _ hb
  refine ⟨hc, hb, (LinearMap.ker h)ᗮ.subtype ∘ₗ e.symm.toLinearMap, ?_, ?_⟩
  · apply LinearMap.ext
    intro y
    exact e.apply_symm_apply y
  · rw [LinearMap.range_comp_of_range_eq_top _ e.symm.range, Submodule.range_subtype]
