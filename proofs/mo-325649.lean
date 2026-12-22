import OMAStatements.S_mo_325649

open CategoryTheory OMA.S_mo_325649

namespace OMA.BaseChangeProof

private theorem thetaAdjunct
    {X₁ Y₁ X₂ Y₂ : Type} [Category X₁] [Category Y₁] [Category X₂] [Category Y₂]
    {L₁ : X₁ ⥤ Y₁} {J₁ : Y₁ ⥤ X₁} (a₁ : L₁ ⊣ J₁)
    {L₂ : X₂ ⥤ Y₂} {J₂ : Y₂ ⥤ X₂} (a₂ : L₂ ⊣ J₂)
    {F : Y₂ ⥤ Y₁} {P : X₂ ⥤ X₁} (s : J₂ ⋙ P ⟶ F ⋙ J₁) (A : X₂) :
    a₁.unit.app (P.obj A) ≫ J₁.map ((baseChangeTheta a₁ a₂ s).app A) =
      P.map (a₂.unit.app A) ≫ s.app (L₂.obj A) := by
  have h :
      (a₁.homEquiv (P.obj A) (F.obj (L₂.obj A))).symm
        (P.map (a₂.unit.app A) ≫ s.app (L₂.obj A)) =
          (baseChangeTheta a₁ a₂ s).app A := by
    simp only [baseChangeTheta, Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  simpa only [Adjunction.homEquiv_unit, Equiv.apply_symm_apply] using
    congrArg (a₁.homEquiv (P.obj A) (F.obj (L₂.obj A))) h.symm

private theorem thetaPaste
    {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type}
    [Category X₁] [Category Y₁] [Category X₂] [Category Y₂] [Category X₃] [Category Y₃]
    {L₁ : X₁ ⥤ Y₁} {J₁ : Y₁ ⥤ X₁} (a₁ : L₁ ⊣ J₁)
    {L₂ : X₂ ⥤ Y₂} {J₂ : Y₂ ⥤ X₂} (a₂ : L₂ ⊣ J₂)
    {L₃ : X₃ ⥤ Y₃} {J₃ : Y₃ ⥤ X₃} (a₃ : L₃ ⊣ J₃)
    {F : Y₂ ⥤ Y₁} {P : X₂ ⥤ X₁} {G : Y₃ ⥤ Y₂} {Q : X₃ ⥤ X₂}
    {H : Y₃ ⥤ Y₁} {T : X₃ ⥤ X₁} (m : H ≅ G ⋙ F) (n : T ≅ Q ⋙ P)
    (s : J₂ ⋙ P ⟶ F ⋙ J₁) (t : J₃ ⋙ Q ⟶ G ⋙ J₂) (A : X₃) :
    (baseChangeTheta a₁ a₃ (pasteSigma m n s t)).app A =
      L₁.map (n.hom.app A) ≫ (baseChangeTheta a₁ a₂ s).app (Q.obj A) ≫
        F.map ((baseChangeTheta a₂ a₃ t).app A) ≫ m.inv.app (L₃.obj A) := by
  apply (a₁.homEquiv (T.obj A) (H.obj (L₃.obj A))).injective
  simp only [Adjunction.homEquiv_unit, thetaAdjunct, pasteSigma, Functor.map_comp]
  rw [a₁.unit_naturality_assoc]
  simp only [Functor.comp_obj]
  rw [← Category.assoc (a₁.unit.app (P.obj (Q.obj A))), thetaAdjunct, Category.assoc]
  have hn := n.hom.naturality_assoc (a₃.unit.app A)
    (P.map (t.app (L₃.obj A)) ≫ s.app (G.obj (L₃.obj A)) ≫ J₁.map (m.inv.app (L₃.obj A)))
  have hs := s.naturality_assoc ((baseChangeTheta a₂ a₃ t).app A) (J₁.map (m.inv.app (L₃.obj A)))
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hn hs
  rw [hn, ← hs, ← P.map_comp_assoc, ← thetaAdjunct a₂ a₃ t A, P.map_comp, Category.assoc]

end OMA.BaseChangeProof

open OMA.BaseChangeProof

theorem OMA.solution : type_of% @OMA.S_mo_325649.main := by
  refine ⟨thetaPaste, ?_, ?_, ?_⟩
  · intro X₁ Y₁ X₂ Y₂ X₃ Y₃ _ _ _ _ _ _
      L₁ J₁ a₁ L₂ J₂ a₂ L₃ J₃ a₃ F Rf p P Rf' p' G Rg q Q Rg' q' s t
    have hp (C : Y₃) :
        (restrictionMate (p.comp q) (p'.comp q') (pastePsi s t)).app C =
          (restrictionMate p p' s).app (Rg.obj C) ≫ Rf'.map ((restrictionMate q q' t).app C) := by
      simp only [restrictionMate, pastePsi, Adjunction.comp_unit_app, Adjunction.comp_counit_app,
        Functor.comp_obj, Functor.comp_map, Functor.map_comp, Category.assoc]
      simp only [← Rf'.map_comp]
      congr 1
      rw [← q'.unit_naturality_assoc, ← q'.unit_naturality_assoc]
      have ht := t.naturality_assoc (p.counit.app (Rg.obj C)) (J₃.map (q.counit.app C))
      simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at ht
      have hm := congrArg (fun f => Rf'.map (Rg'.map f)) ht
      simp only [Functor.map_comp] at hm ⊢
      rw [hm]
    refine ⟨hp, ?_⟩
    intro i j k hi hj hk A
    have hinv : k.inv = pasteSigma (Iso.refl _) (Iso.refl _) i.inv j.inv := by
      apply NatTrans.ext
      funext C
      have h := hp C
      rw [← hi, ← hj, ← hk] at h
      rw [← cancel_epi (k.hom.app C), k.hom_inv_id_app, h]
      simp only [pasteSigma, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
        Functor.comp_obj, Functor.map_id, Category.id_comp, Category.comp_id]
      rw [Category.assoc, ← Rf'.map_comp_assoc, j.hom_inv_id_app]
      simp only [Functor.map_id, Category.id_comp, i.hom_inv_id_app, Functor.comp_obj]
    rw [hinv]
    simpa only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Functor.map_id, Functor.comp_obj,
      Category.id_comp, Category.comp_id] using
      thetaPaste a₁ a₂ a₃ (Iso.refl _) (Iso.refl _) i.inv j.inv A
  · intro X₁ Y₁ X₂ Y₂ _ _ _ _ L₁ J₁ a₁ L₂ J₂ a₂ F P s θ
    constructor
    · intro h
      apply NatTrans.ext
      funext A
      apply (a₁.homEquiv (P.obj A) (F.obj (L₂.obj A))).injective
      simp only [Adjunction.homEquiv_unit, thetaAdjunct, h]
    · rintro rfl A
      exact thetaAdjunct a₁ a₂ s A
  · intro X Y _ _ L J a A
    simp [baseChangeTheta, a.left_triangle_components]
