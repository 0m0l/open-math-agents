import Mathlib

/-!
# A counterexample to the finite-limit and finite-colimit requirement for representable sheaves

Source: https://mathoverflow.net/questions/262337/the-intrinsic-meaning-of-abelian-sheaf-cohomology-of-a-category

This answers Question 2, concerning the canonical embedding of internal abelian groups into
abelian sheaves for a subcanonical topology. The base is the category of small topological
spaces. Using sets one universe higher makes its presheaf site small in the ambient universe.
For every subcanonical topology the canonical comparison sends an internal abelian group to
its representable presheaf of abelian groups, viewed as a sheaf. No such comparison preserves
both finite limits and finite colimits that exist in the source.
-/

namespace OMA.S_mo_262337

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MonObj

abbrev Spaces := TopCat.{0}

private def liftAddHom {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) :
    ULift.{1} (Additive A) →+ ULift.{1} (Additive B) where
  toFun x := ⟨f x.down⟩
  map_zero' := congrArg ULift.up f.map_one
  map_add' x y := congrArg ULift.up (f.map_mul x.down y.down)

def groupPresheaf : CommGrp Spaces ⥤ Spacesᵒᵖ ⥤ AddCommGrpCat.{1} where
  obj G := {
    obj X := AddCommGrpCat.of (ULift.{1} (Additive (X.unop ⟶ G.X)))
    map f := AddCommGrpCat.ofHom (liftAddHom ((yonedaGrpObj G.X).map f).hom) }
  map f := {
    app X := AddCommGrpCat.ofHom (liftAddHom ((yonedaGrp.map f.hom).app X).hom)
    naturality := by
      intro X Y k
      apply AddCommGrpCat.ext
      intro x
      apply ULift.ext
      exact Category.assoc k.unop x.down f.hom.hom.hom }

/-- The abelian group object is compared with its actual group-valued Yoneda sheaf. -/
def compare (J : GrothendieckTopology Spaces) [J.Subcanonical] :
    CommGrp Spaces ⥤ Sheaf J AddCommGrpCat.{1} :=
  ObjectProperty.lift _ groupPresheaf (fun X => by
    apply (Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat.{1})).mpr
    exact (GrothendieckTopology.uliftYoneda.{1} J |>.obj X.X).property)

theorem main : ∀ (J : GrothendieckTopology Spaces), ∀ [J.Subcanonical],
    ¬ (PreservesFiniteLimits (compare J) ∧ PreservesFiniteColimits (compare J)) := by
  sorry

end OMA.S_mo_262337
