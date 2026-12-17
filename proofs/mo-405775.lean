import OMAStatements.S_mo_405775
import Mathlib

namespace OMA.P405775

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

universe u v u' v'

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C]

theorem eHomEquiv_comp' {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V g ≫ eHomWhiskerRight V f Z := by
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc, tensorHom_def',
    Category.assoc]

def ih {P : Cᵒᵖ ⥤ V} {L : C} (i : (eHomFunctor V C).flip.obj L ≅ P) (X : C) :
    (X ⟶[V] L) ⟶ P.obj (op X) := i.hom.app (op X)

def ii {P : Cᵒᵖ ⥤ V} {L : C} (i : (eHomFunctor V C).flip.obj L ≅ P) (X : C) :
    P.obj (op X) ⟶ (X ⟶[V] L) := i.inv.app (op X)

theorem ih_ii {P : Cᵒᵖ ⥤ V} {L : C} (i : (eHomFunctor V C).flip.obj L ≅ P) (X : C) :
    ih i X ≫ ii i X = 𝟙 _ := i.hom_inv_id_app (op X)

theorem ii_ih {P : Cᵒᵖ ⥤ V} {L : C} (i : (eHomFunctor V C).flip.obj L ≅ P) (X : C) :
    ii i X ≫ ih i X = 𝟙 _ := i.inv_hom_id_app (op X)

theorem nat_ih {P : Cᵒᵖ ⥤ V} {L : C} (i : (eHomFunctor V C).flip.obj L ≅ P) {X Y : C}
    (f : X ⟶ Y) : eHomWhiskerRight V f L ≫ ih i X = ih i Y ≫ P.map f.op :=
  i.hom.naturality f.op

noncomputable def repBy (P : Cᵒᵖ ⥤ V) (L : C) (i : (eHomFunctor V C).flip.obj L ≅ P) :
    (P ⋙ coyoneda.obj (op (𝟙_ V))).RepresentableBy L where
  homEquiv {X} :=
    { toFun := fun f => eHomEquiv V f ≫ ih i X
      invFun := fun g => (eHomEquiv V).symm (g ≫ ii i X)
      left_inv := fun f => by
        simp only [Category.assoc, ih_ii, Category.comp_id, Equiv.symm_apply_apply]
      right_inv := fun g => by
        simp only [Equiv.apply_symm_apply, Category.assoc, ii_ih, Category.comp_id] }
  homEquiv_comp {X Y} f g := by
    show eHomEquiv V (f ≫ g) ≫ ih i X = (eHomEquiv V g ≫ ih i Y) ≫ P.map f.op
    rw [eHomEquiv_comp', Category.assoc, nat_ih, Category.assoc]

end OMA.P405775

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_405775.main := by
  intro V _ _ C _ _ P L i
  exact ⟨(Functor.Elements.isInitialOfRepresentableBy (OMA.P405775.repBy P L i)).op⟩
