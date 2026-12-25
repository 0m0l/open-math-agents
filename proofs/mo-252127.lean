import OMAStatements.S_mo_252127

open AlgebraicGeometry CategoryTheory
open OMA.S_mo_252127

theorem OMA.solution : type_of% @OMA.S_mo_252127.main := by
  intro F R K _ _ _ _ _ _ x hReduction hNoModel
  constructor
  · rintro ⟨y, hLift⟩
    apply hNoModel
    refine ⟨yonedaEquiv y, ?_⟩
    simpa only [hLift, classifyingMap, Equiv.apply_symm_apply]
      using yonedaEquiv_naturality y (specMap (algebraMap R K))
  · obtain ⟨L, hField, hAlg, hBaseAlg, hTower, hFinite, y, hModel⟩ := hReduction
    refine ⟨L, hField, hAlg, hBaseAlg, hTower, hFinite, ?_, classifyingMap F y, ?_⟩
    · simp only [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [← IsScalarTower.algebraMap_eq R (integralClosure R L) L,
        ← IsScalarTower.algebraMap_eq R K L]
    · apply yonedaEquiv.injective
      simpa only [← yonedaEquiv_naturality, classifyingMap, Equiv.apply_symm_apply] using hModel
