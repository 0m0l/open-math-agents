import Mathlib

/-!
# Homotopy theory of suplattices

Source: https://mathoverflow.net/questions/161190
Credit: @bufoproover

Does the category of simplicial suplattices admit a model structure in which
the forgetful functor to simplicial sets creates the weak equivalences and
fibrations? In particular, does every simplicial suplattice have a fibrant
replacement?

A suplattice is a poset with all suprema, including the empty supremum.
It is represented by a complete lattice, but morphisms need only preserve
arbitrary suprema, not infima. Simplicial objects are contravariant functors
on the simplex category, with degrees starting at zero. The forgetful
functor takes underlying sets degree by degree, in the same universe.

Creation means that a map belongs to the indicated class exactly when its
underlying simplicial map belongs to the corresponding Kan–Quillen class.
The fibrations are the Kan fibrations, tested against all horns in positive
dimensions, including the outer horns. A Kan–Quillen weak equivalence is
expressed as a composite of an anodyne extension followed by a map with
the right lifting property against every monomorphism of simplicial sets.
A fibrant replacement is a weak equivalence from the given simplicial
suplattice to one whose underlying simplicial set is a Kan complex.
No functorial choice of replacements is required.
-/

namespace OMA.S_mo_161190

open CategoryTheory HomotopicalAlgebra
open SSet.modelCategoryQuillen

abbrev supLatCategory.{u} : Category.{u} CompleteLat.{u} where
  Hom X Y := sSupHom (↥X) (↥Y)
  id X := sSupHom.id (↥X)
  comp f g := sSupHom.comp g f
  id_comp := by
    intros
    apply DFunLike.ext
    intro x
    rfl
  comp_id := by
    intros
    apply DFunLike.ext
    intro x
    rfl
  assoc := by
    intros
    apply DFunLike.ext
    intro x
    rfl

abbrev SimplicialSupLat.{u} :=
  @SimplicialObject CompleteLat.{u} supLatCategory.{u}

def supLatForget.{u} :
    letI : Category.{u} CompleteLat.{u} := supLatCategory
    CompleteLat.{u} ⥤ Type u :=
  letI : Category.{u} CompleteLat.{u} := supLatCategory
  { obj := fun X => ↥X
    map := fun {X Y} f =>
      TypeCat.ofHom (fun x => (show sSupHom (↥X) (↥Y) from f) x)
    map_id := by intro X; rfl
    map_comp := by intros; rfl }

def simplicialForget.{u} : SimplicialSupLat.{u} ⥤ SSet.{u} :=
  letI : Category.{u} CompleteLat.{u} := supLatCategory
  (SimplicialObject.whiskering CompleteLat.{u} (Type u)).obj supLatForget

def kanQuillenWeakEquivalence.{u} {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ (Z : SSet.{u}) (i : X ⟶ Z) (p : Z ⟶ Y),
    f = i ≫ p ∧ (fibrations SSet.{u}).llp i ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp p

theorem main :
    let C := SimplicialSupLat
    let U : C ⥤ SSet := simplicialForget
    (∃ M : ModelCategory C,
      letI := M
      ∀ (X Y : C) (f : X ⟶ Y),
        (Fibration f ↔ Fibration (U.map f)) ∧
        (WeakEquivalence f ↔ kanQuillenWeakEquivalence (U.map f))) ∧
    (∀ X : C, ∃ (Y : C) (f : X ⟶ Y),
      IsFibrant (U.obj Y) ∧ kanQuillenWeakEquivalence (U.map f)) := by
  sorry

end OMA.S_mo_161190
