import OMAStatements.S_mo_254397
import Mathlib
open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_254397.main := by
  intro d G M _ _ _ _ _ _ _ _ _ n c₁ c₂ h
  have e := HomologicalComplex.homologyπ_naturality
    (OMA.S_mo_254397.integerChains.map (OMA.S_mo_254397.orbitProjection G M)) n
  show _ = _
  have e1 := congrArg (fun f => f.hom c₁) e
  have e2 := congrArg (fun f => f.hom c₂) e
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e1 e2
  simp only []
  exact e1.symm.trans ((congrArg _ h).trans e2)
