import OMAStatements.S_mo_29939

open OMA.S_mo_29939 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_29939.main := by
  intro A B M _ _ _ _ _ _ _ p _ q _ _ hflat
  let P := Localization.AtPrime p
  let Q := Localization.AtPrime q
  let N := LocalizedModule q.primeCompl M
  let g := LocalizedModule.mkLinearMap q.primeCompl M
  have hN : Module.Flat A N := by
    refine Module.Flat.iff_lTensor_injectiveₛ.mpr fun P _ _ U => ?_
    rw [← AlgebraTensorModule.coe_lTensor (A := B)]
    rw [← IsLocalizedModule.map_lTensor (R := A) B q.primeCompl U.subtype g]
    apply IsLocalizedModule.map_injective
    rw [AlgebraTensorModule.coe_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap U.subtype Subtype.val_injective
  let : Algebra P Q :=
    Localization.AtPrime.algebraOfLiesOver p q
  let : Module P N := localizedScalars p q
  have hcompat : IsScalarTower A P N :=
    IsScalarTower.of_algebraMap_smul fun r x => by
      change algebraMap _ Q (algebraMap A P r) • x = _
      rw [← IsScalarTower.algebraMap_apply A _ _]
      exact IsScalarTower.algebraMap_smul _ r x
  exact (Module.flat_iff_of_isLocalization P p.primeCompl N).mpr hN
