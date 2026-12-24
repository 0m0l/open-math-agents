import OMAStatements.S_mo_313748
import Mathlib

-- Problem: mo-313748
-- Upstream: https://mathoverflow.net/questions/313748
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open CategoryTheory

namespace OMA.Aux_mo_313748

variable {C D : Type} [Category.{0} C] [Category.{0} D] (F : C ⥤ D)
  [F.core.IsEquivalence]

lemma liftIso {X Y : C} (e : F.obj X ≅ F.obj Y) :
    ∃ i : X ≅ Y, F.map i.hom = e.hom := by
  obtain ⟨i, hi⟩ := F.core.map_surjective (X := ⟨X⟩) (Y := ⟨Y⟩) (⟨e⟩ : F.core.obj ⟨X⟩ ⟶ F.core.obj ⟨Y⟩)
  exact ⟨i.iso, congrArg (fun k => k.iso.hom) hi⟩

lemma reflectId {X : C} (i : X ≅ X) (h : F.map i.hom = 𝟙 (F.obj X)) :
    i.hom = 𝟙 X := by
  have he : (CoreHom.mk i : (⟨X⟩ : Core C) ⟶ ⟨X⟩) = 𝟙 (⟨X⟩ : Core C) := by
    apply F.core.map_injective
    rw [F.core.map_id]
    exact Core.hom_ext h
  exact congrArg (fun k => k.iso.hom) he

lemma cover (Y : D) : ∃ X : C, Nonempty (F.obj X ≅ Y) :=
  ⟨(F.core.objPreimage ⟨Y⟩).of, ⟨(F.core.objObjPreimageIso ⟨Y⟩).hom.iso⟩⟩

end OMA.Aux_mo_313748

open OMA.Aux_mo_313748

theorem OMA.solution : type_of% @OMA.S_mo_313748.main := by
  intro C D _ _ F hF hA
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨cover F⟩⟩
  · intro X Y f g h
    obtain ⟨i, hi⟩ := liftIso F.mapArrow (X := Arrow.mk f) (Y := Arrow.mk g)
      (Arrow.isoMk' (F.map f) (F.map g) (Iso.refl _) (Iso.refl _) (by simp [h]))
    have hl : i.hom.left = 𝟙 X :=
      reflectId F (X := X) (Arrow.leftFunc.mapIso (X := Arrow.mk f) (Y := Arrow.mk g) i)
        (congrArg (fun k => k.left) hi)
    have hr : i.hom.right = 𝟙 Y :=
      reflectId F (X := Y) (Arrow.rightFunc.mapIso (X := Arrow.mk f) (Y := Arrow.mk g) i)
        (congrArg (fun k => k.right) hi)
    simpa only [hl, hr, Category.id_comp, Category.comp_id] using (Arrow.w_mk i.hom).symm
  · intro X Y f
    obtain ⟨a, ⟨e⟩⟩ := cover F.mapArrow (Arrow.mk f)
    obtain ⟨l, hl⟩ := liftIso F (X := X) (Y := a.left) (Arrow.leftFunc.mapIso e.symm)
    obtain ⟨r, hr⟩ := liftIso F (X := a.right) (Y := Y) (Arrow.rightFunc.mapIso e)
    refine ⟨l.hom ≫ a.hom ≫ r.hom, ?_⟩
    rw [Functor.map_comp, Functor.map_comp, hl, hr]
    change e.inv.left ≫ F.map a.hom ≫ e.hom.right = f
    erw [← Arrow.w_mk e.hom, ← Category.assoc]
    have he : e.inv.left ≫ e.hom.left = 𝟙 (F.obj X) :=
      (Arrow.leftFunc.mapIso e).inv_hom_id
    erw [he, Category.id_comp]
