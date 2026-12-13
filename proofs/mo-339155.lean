import OMAStatements.S_mo_339155

theorem OMA.solution : type_of% @OMA.S_mo_339155.main := by
  intro X Y _ _ _ _ _ _ F t hF A hA B hB v hv hk hcl _ hc w hw hleft
  have maximal : IsCoatom (A t).range :=
    isSimpleModule_iff_isCoatom.mp ((isSimpleModule_iff ℝ _).mpr (is_simple_module_of_finrank_eq_one hc))
  have proper : w.ker ≠ ⊤ := by
    intro h
    apply hw
    ext y
    exact (show y ∈ w.ker from h.symm ▸ Submodule.mem_top)
  have hle : (A t).range ≤ w.ker := by
    rintro y ⟨x, rfl⟩
    exact hleft x
  have he := hle.antisymm ((isCoatom_iff_ge_of_le.mp maximal).2 _ proper hle)
  refine ⟨he, ?_, (w.comp ((ContinuousLinearMap.apply ℝ Y) v)).hasFDerivAt.comp_hasDerivAt t hB, ?_⟩
  · change v ∈ (A t).ker
    rw [hk]
    exact Submodule.mem_span_singleton_self v
  · rw [he]
    rfl
