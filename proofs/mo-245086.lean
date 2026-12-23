import OMAStatements.S_mo_245086

theorem OMA.solution : type_of% @OMA.S_mo_245086.main := by
  intro A K L _ _ _ _ _ _ _ _ _ _ _ _
  have hA : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective A L).2 hA
  have : Module.IsTorsionFree A L := inferInstance
  haveI : Module.IsTorsionFree A (integralClosure A L) := inferInstance
  haveI : Module.Free A (integralClosure A L) := Module.free_of_finite_type_torsion_free'
  have hloc := IsIntegralClosure.isLocalization A K L (integralClosure A L)
  let b := Module.Basis.localizationLocalization K (nonZeroDivisors A) L (Module.Free.chooseBasis A (integralClosure A L))
  have h1 := Module.finrank_eq_card_basis b
  exact ⟨(Module.Free.chooseBasis A (integralClosure A L)).reindex (Fintype.equivOfCardEq (by simpa using h1.symm))⟩
