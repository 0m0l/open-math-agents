import OMAStatements.S_mo_325649
import Mathlib.CategoryTheory.Adjunction.Mates

open CategoryTheory OMA.S_mo_325649

namespace OMA.P_mo_325649

theorem thetaAdjunct {X Y U V : Type} [Category X] [Category Y] [Category U] [Category V]
    {L : X ⥤ Y} {S : Y ⥤ X} (adj : L ⊣ S)
    {M : U ⥤ V} {T : V ⥤ U} (adj' : M ⊣ T)
    {F : V ⥤ Y} {P : U ⥤ X} (σ : T ⋙ P ⟶ F ⋙ S) (A : U) :
    adj.homEquiv (P.obj A) (F.obj (M.obj A)) ((baseChangeTheta adj adj' σ).app A) =
      P.map (adj'.unit.app A) ≫ σ.app (M.obj A) := by
  apply (Equiv.apply_eq_iff_eq_symm_apply _).2
  simp only [Adjunction.homEquiv_counit, baseChangeTheta, Functor.map_comp, Category.assoc]

theorem pasteTheta
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type} [Category X₁] [Category Y₁]
    [Category X₂] [Category Y₂] [Category X₃] [Category Y₃]
    {L₁ : X₁ ⥤ Y₁} {S₁ : Y₁ ⥤ X₁} (a₁ : L₁ ⊣ S₁)
    {L₂ : X₂ ⥤ Y₂} {S₂ : Y₂ ⥤ X₂} (a₂ : L₂ ⊣ S₂)
    {L₃ : X₃ ⥤ Y₃} {S₃ : Y₃ ⥤ X₃} (a₃ : L₃ ⊣ S₃)
    {F : Y₂ ⥤ Y₁} {P : X₂ ⥤ X₁} {G : Y₃ ⥤ Y₂} {Q : X₃ ⥤ X₂}
    {H : Y₃ ⥤ Y₁} {W : X₃ ⥤ X₁} (μ : H ≅ G ⋙ F) (ν : W ≅ Q ⋙ P)
    (σ : S₂ ⋙ P ⟶ F ⋙ S₁) (τ : S₃ ⋙ Q ⟶ G ⋙ S₂) (A : X₃) :
    (baseChangeTheta a₁ a₃ (pasteSigma μ ν σ τ)).app A =
      L₁.map (ν.hom.app A) ≫ (baseChangeTheta a₁ a₂ σ).app (Q.obj A) ≫
        F.map ((baseChangeTheta a₂ a₃ τ).app A) ≫ μ.inv.app (L₃.obj A) := by
  apply (a₁.homEquiv (W.obj A) (H.obj (L₃.obj A))).injective
  rw [thetaAdjunct, a₁.homEquiv_naturality_left, a₁.homEquiv_naturality_right]
  simp only [Functor.comp_obj, thetaAdjunct]
  let t := (baseChangeTheta a₂ a₃ τ).app A
  have hσ : P.map (S₂.map t) ≫ σ.app (G.obj (L₃.obj A)) =
      σ.app (L₂.obj (Q.obj A)) ≫ S₁.map (F.map t) := σ.naturality t
  have hν : W.map (a₃.unit.app A) ≫ ν.hom.app (S₃.obj (L₃.obj A)) =
      ν.hom.app A ≫ P.map (Q.map (a₃.unit.app A)) := ν.hom.naturality (a₃.unit.app A)
  have ht : a₂.unit.app (Q.obj A) ≫ S₂.map t =
      Q.map (a₃.unit.app A) ≫ τ.app (L₃.obj A) := thetaAdjunct a₂ a₃ τ A
  simp only [pasteSigma, Functor.map_comp, Category.assoc]
  change _ = ν.hom.app A ≫ P.map (a₂.unit.app (Q.obj A)) ≫
    σ.app (L₂.obj (Q.obj A)) ≫ S₁.map (F.map t) ≫ S₁.map (μ.inv.app (L₃.obj A))
  slice_lhs 1 2 => rw [hν]
  slice_rhs 3 4 => rw [← hσ]
  slice_rhs 2 3 => rw [← P.map_comp, ht, P.map_comp]
  simp only [Category.assoc]

end OMA.P_mo_325649

open OMA.P_mo_325649

theorem OMA.solution : type_of% @OMA.S_mo_325649.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X₁ Y₁ X₂ Y₂ X₃ Y₃ _ _ _ _ _ _ L₁ S₁ a₁ L₂ S₂ a₂ L₃ S₃ a₃
      F P G Q H W μ ν σ τ A
    exact pasteTheta a₁ a₂ a₃ μ ν σ τ A
  · intro X₁ Y₁ X₂ Y₂ X₃ Y₃ _ _ _ _ _ _ L₁ S₁ a₁ L₂ S₂ a₂ L₃ S₃ a₃
      f F af p P ap g G ag q Q aq ψ χ
    have hpaste (C : Y₃) :
        (restrictionMate (af.comp ag) (ap.comp aq) (pastePsi ψ χ)).app C =
          (restrictionMate af ap ψ).app (G.obj C) ≫
          P.map ((restrictionMate ag aq χ).app C) := by
      let α := TwoSquare.mk S₁ f p S₂ ψ
      let β := TwoSquare.mk S₂ g q S₃ χ
      have h := congrArg (fun w => w.natTrans.app C) (mateEquiv_hcomp af ap ag aq α β)
      simpa [restrictionMate, pastePsi, mateEquiv, TwoSquare.vComp, TwoSquare.hComp,
        α, β, Category.assoc] using h
    refine ⟨hpaste, ?_⟩
    intro r s u hr hs hu A
    have hi : u.inv = pasteSigma (Iso.refl _) (Iso.refl _) r.inv s.inv := by
      apply NatTrans.ext
      funext C
      have hh : u.hom.app C = r.hom.app (G.obj C) ≫ P.map (s.hom.app C) := by
        rw [hu, hpaste, hr, hs]
      have hh' := congrArg (fun k => u.inv.app C ≫ k ≫
        P.map (s.inv.app C) ≫ r.inv.app (G.obj C)) hh
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc] at hh'
      rw [← P.map_comp_assoc, Iso.hom_inv_id_app] at hh'
      simpa [pasteSigma] using hh'.symm
    rw [hi]
    simpa using pasteTheta a₁ a₂ a₃ (Iso.refl (G ⋙ F)) (Iso.refl (Q ⋙ P)) r.inv s.inv A
  · intro X Y U V _ _ _ _ L S adj M T adj' F P σ θ
    constructor
    · intro h
      apply NatTrans.ext
      funext A
      apply (adj.homEquiv (P.obj A) (F.obj (M.obj A))).injective
      rw [thetaAdjunct]
      exact h A
    · rintro rfl A
      exact thetaAdjunct adj adj' σ A
  · intro X Y _ _ L S adj A
    simp [baseChangeTheta]
