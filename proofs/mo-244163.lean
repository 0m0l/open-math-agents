import OMAStatements.S_mo_244163
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_244163.main := by
  intro A B C _ _ _ _ _ _ _ _ _ _ _ F G _ _
  let W := (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A)
  let α := Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv DerivedCategory.Plus.Qh ≫ Functor.whiskerLeft F.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnit ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus ≫ (Functor.associator _ _ _).hom
  let θ := (F ⋙ G).rightDerivedFunctorPlus.rightDerivedDesc (F ⋙ G).rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso A) (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) α
  refine ⟨θ, ⟨?_, ?_⟩, ?_⟩
  · exact Functor.rightDerived_fac _ _ _ _ _
  · intro h
    have hfac : (F ⋙ G).rightDerivedFunctorPlusUnit ≫ Functor.whiskerLeft DerivedCategory.Plus.Qh θ = α := Functor.rightDerived_fac _ _ _ _ _
    have key : ∀ Y, IsIso (θ.app Y) := by
      intro Y
      have : ((InjectiveObject.ι A).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).EssSurj := by infer_instance
      let K := ((InjectiveObject.ι A).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).objPreimage Y
      let e := ((InjectiveObject.ι A).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).objObjPreimageIso Y
      rw [← NatTrans.isIso_app_iff_of_iso θ e]
      let X := (InjectiveObject.ι A).mapHomotopyCategoryPlus.obj K
      change IsIso (θ.app (DerivedCategory.Plus.Qh.obj X))
      have h1 := h K
      have h2 : IsIso (F.rightDerivedFunctorPlusUnit.app X) := by dsimp [X]; infer_instance
      have h3 : IsIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app X) := by dsimp [X]; infer_instance
      have h4 : IsIso (α.app X) := by
        dsimp only [α, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app]
        infer_instance
      have h5 := NatTrans.congr_app hfac X
      rw [NatTrans.comp_app, Functor.whiskerLeft_app] at h5
      rw [← h5] at h4
      exact IsIso.of_isIso_comp_left ((F ⋙ G).rightDerivedFunctorPlusUnit.app X) _
    exact NatIso.isIso_of_isIso_app θ
  · rintro θ' ⟨h, -⟩
    exact Functor.rightDerived_ext (F ⋙ G).rightDerivedFunctorPlus (F ⋙ G).rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso A) _ _ _ (h.trans (Functor.rightDerived_fac _ _ _ _ _).symm)
