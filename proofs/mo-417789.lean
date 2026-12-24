import OMAStatements.S_mo_417789
import Mathlib

-- Problem: mo-417789
-- Upstream: https://mathoverflow.net/questions/417789
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_417789
namespace OMA.Aux_mo_417789
variable {C D : Type} [SmallCategory C] [SmallCategory D] [HasLimits D]
abbrev diagram (X : (C ⥤ Type)ᵒᵖ) :=
  CategoryOfElements.π X.unop ⋙ relativeCompletionEmbedding C

noncomputable def canonical (X : (C ⥤ Type)ᵒᵖ) : Cone (diagram X) where
  pt := X
  π :=
    { app := fun i => ((coyonedaEquiv (F := X.unop) (X := i.1)).symm i.2).op
      naturality := by
        intro i j f
        erw [Functor.const_obj_map, Category.id_comp]
        apply Quiver.Hom.unop_inj
        change (coyonedaEquiv (F := X.unop) (X := j.1)).symm j.2 =
          coyoneda.map f.val.op ≫ (coyonedaEquiv (F := X.unop) (X := i.1)).symm i.2
        erw [← coyonedaEquiv_symm_map, f.property] }

variable {X : (C ⥤ Type)ᵒᵖ}
noncomputable def leg (s : Cone (diagram X)) (i : X.unop.Elements) :
    coyoneda.obj (op i.1) ⟶ s.pt.unop := (s.π.app i).unop

noncomputable def assemble (s : Cone (diagram X)) : X.unop ⟶ s.pt.unop where
  app A := TypeCat.ofHom fun x => coyonedaEquiv (leg s ⟨A,x⟩)
  naturality := by
    intro A B f
    ext x
    change coyonedaEquiv (leg s ⟨B,X.unop.map f x⟩) =
      s.pt.unop.map f (coyonedaEquiv (leg s ⟨A,x⟩))
    rw [coyonedaEquiv_naturality]
    apply congrArg coyonedaEquiv
    exact congrArg Quiver.Hom.unop (s.w (CategoryOfElements.homMk
      ⟨A,x⟩ ⟨B,X.unop.map f x⟩ f rfl)).symm

noncomputable def density (X : (C ⥤ Type)ᵒᵖ) : IsLimit (canonical X) where
  lift s := (assemble s).op
  fac s i := by
    apply Quiver.Hom.unop_inj
    change (coyonedaEquiv (F := X.unop) (X := i.1)).symm i.2 ≫ assemble s = leg s i
    apply coyonedaEquiv.injective
    rw [coyonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  uniq s m h := by
    apply Quiver.Hom.unop_inj
    change m.unop = assemble s
    ext A x
    have e : (coyonedaEquiv (F := X.unop) (X := A)).symm x ≫ m.unop = leg s ⟨A,x⟩ :=
      congrArg Quiver.Hom.unop (h ⟨A,x⟩)
    have k := congrArg coyonedaEquiv e
    erw [coyonedaEquiv_comp, Equiv.apply_symm_apply] at k
    exact k

abbrev family (F : C ⥤ D) (X : (C ⥤ Type)ᵒᵖ) :=
  CategoryOfElements.π X.unop ⋙ F

noncomputable def extension (F : C ⥤ D) : (C ⥤ Type)ᵒᵖ ⥤ D where
  obj X := limit (family F X)
  map {X Y} f := limit.lift (family F Y)
    { pt := limit (family F X)
      π := { app := fun i => limit.π (family F X) (f.unop.mapElements.obj i)
             naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

noncomputable def restrictIso (F : C ⥤ D) : relativeCompletionEmbedding C ⋙ extension F ≅ F :=
  NatIso.ofComponents (fun A =>
    { hom := limit.π (family F ((relativeCompletionEmbedding C).obj A)) ⟨A, 𝟙 A⟩
      inv := limit.lift (family F ((relativeCompletionEmbedding C).obj A))
        { pt := F.obj A
          π := { app := fun i => F.map i.2
                 naturality := fun _ _ _ => Subsingleton.elim _ _ } }
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }) (fun _ => Subsingleton.elim _ _)

noncomputable def compareObj (G H : (C ⥤ Type)ᵒᵖ ⥤ D) [PreservesLimits H]
    (e : relativeCompletionEmbedding C ⋙ G ≅ relativeCompletionEmbedding C ⋙ H)
    (X : (C ⥤ Type)ᵒᵖ) : G.obj X ⟶ H.obj X :=
  (isLimitOfPreserves H (density X)).lift
    { pt := G.obj X
      π := { app := fun i => G.map ((canonical X).π.app i) ≫ e.hom.app i.1
             naturality := fun _ _ _ => Subsingleton.elim _ _ } }

end OMA.Aux_mo_417789

open OMA.Aux_mo_417789

theorem OMA.solution : type_of% @OMA.S_mo_417789.main := by
  refine ⟨fun C _ => ⟨inferInstance, inferInstance⟩, ?_, ?_, ?_⟩
  · intro C inst
    exact ⟨⟨Functor.FullyFaithful.ofFullyFaithful _⟩, preservesColimits_rightOp coyoneda,
      inferInstance⟩
  · intro C inst X
    exact ⟨canonical X, rfl, ⟨density X⟩⟩
  · intro C inst D cat lim F
    refine ⟨⟨extension F, ⟨restrictIso F⟩⟩, ?_⟩
    rintro G H p q ⟨e⟩ ⟨f⟩
    exact ⟨NatIso.ofComponents (fun X =>
      { hom := compareObj G H (e ≪≫ f.symm) X
        inv := compareObj H G (f ≪≫ e.symm) X
        hom_inv_id := Subsingleton.elim _ _
        inv_hom_id := Subsingleton.elim _ _ }) (fun _ => Subsingleton.elim _ _)⟩
