import OMAStatements.S_mo_268068
import Mathlib

open CategoryTheory CategoryTheory.Grothendieck OMA.S_mo_268068
universe u v w x y
namespace SectionComparison
variable {J : Type u} [SmallCategory J] (C : J ⥤ Cat.{v,w}) (D : Type x) [Category.{y} D]

def glue : SectionFamily C D ⥤ (Grothendieck C ⥤ D) where
  obj S := functorFrom S.fib S.hom S.hom_id S.hom_comp
  map {S T} a := {
    app := fun X => (a.app X.base).app X.fiber
    naturality := by
      intro X Y f
      have h := congrArg (fun n => n.app X.fiber) (a.comm f.base)
      dsimp [functorFrom] at h ⊢
      rw [Category.assoc, (a.app Y.base).naturality, ← Category.assoc, h, Category.assoc] }

variable {C D}

def recover {S T : SectionFamily C D} (a : (glue C D).obj S ⟶ (glue C D).obj T) :
    SectionHom S T where
  app j := {
    app := fun X => a.app ⟨j,X⟩
    naturality := by
      intro X Y f
      have h := a.naturality ((ι C j).map f)
      dsimp [glue, functorFrom, ι] at h
      simpa [S.hom_id, T.hom_id, eqToHom_map] using h }
  comm := by
    intro i j f
    ext X
    have h := a.naturality ((ιNatTrans (F := C) f).app X)
    dsimp [glue, functorFrom, ιNatTrans, ι] at h
    erw [(S.fib j).map_id, (T.fib j).map_id, Category.comp_id, Category.comp_id] at h
    exact h

def faithfulGlue : (glue C D).FullyFaithful where
  preimage := recover
  map_preimage a := by ext; rfl
  preimage_map a := by change SectionHom _ _ at a; cases a; rfl

def restrict (F : Grothendieck C ⥤ D) : SectionFamily C D where
  fib j := ι C j ⋙ F
  hom f := Functor.whiskerRight (ιNatTrans (F := C) f) F
  hom_id := by
    intro j
    ext X
    have h : (ιNatTrans (F := C) (𝟙 j)).app X = eqToHom (by simp) := by
      dsimp [ιNatTrans, ι]
      erw [Grothendieck.eqToHom_eq (F := C)]
      apply Grothendieck.ext _ _ (by simp)
      simp
      erw [Category.comp_id]
    simp only [Functor.whiskerRight_app, h, eqToHom_map, eqToHom_app]
  hom_comp := by
    intro i j k f g
    ext X
    have h : (ιNatTrans (F := C) (f ≫ g)).app X = (ιNatTrans (F := C) f).app X ≫
        (ιNatTrans (F := C) g).app ((C.map f).toFunctor.obj X) ≫ eqToHom (by simp) := by
      dsimp [ιNatTrans, ι]
      erw [Grothendieck.eqToHom_eq (F := C)]
      apply Grothendieck.ext _ _ (by simp)
      simp
      erw [(C.map (g ≫ 𝟙 k)).toFunctor.map_id,
        (C.map (𝟙 k)).toFunctor.map_id, Category.id_comp, Category.id_comp,
        eqToHom_trans, eqToHom_trans]
      exact (eqToHom_trans _ _).symm
      rfl
    simp only [Functor.whiskerRight_app, h, Functor.map_comp, eqToHom_map,
      NatTrans.comp_app, Functor.whiskerLeft_app, eqToHom_app]

def comparison (F : Grothendieck C ⥤ D) : (glue C D).obj (restrict F) ≅ F :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    have h : (ιNatTrans (F := C) f.base).app X.fiber ≫ (ι C Y.base).map f.fiber = f := by
      dsimp [ιNatTrans, ι]
      apply Grothendieck.ext _ _ (by simp)
      simp
      erw [(C.map (𝟙 Y.base)).toFunctor.map_id, Category.id_comp,
        eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    change (F.map ((ιNatTrans (F := C) f.base).app X.fiber) ≫ F.map ((ι C Y.base).map f.fiber)) ≫ 𝟙 (F.obj Y) = 𝟙 (F.obj X) ≫ F.map f
    erw [Category.comp_id, Category.id_comp, ← F.map_comp, h]
    rfl)

end SectionComparison

open SectionComparison
theorem OMA.solution : type_of% @OMA.S_mo_268068.main := by
  intro J _ C D _
  let := (faithfulGlue (C := C) (D := D)).full
  let := (faithfulGlue (C := C) (D := D)).faithful
  let : (glue C D).EssSurj := ⟨fun F => ⟨restrict F, ⟨comparison F⟩⟩⟩
  let : (glue C D).IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact ⟨(glue C D).asEquivalence.symm⟩

