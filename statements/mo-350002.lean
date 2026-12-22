import Mathlib

namespace OMA.S_mo_350002

open CategoryTheory Limits Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe v u

variable {C : Type u} [Category.{v} C]

/-- The proper face inclusions into a simplex, with commuting triangles. -/
def latchingShape (n : SimplexCategory) : ObjectProperty (Over n) :=
  fun f => Mono f.hom ∧ f.left.len < n.len

abbrev latchingDiagram (X : SimplexCategory ⥤ C) (n : SimplexCategory) :
    (latchingShape n).FullSubcategory ⥤ C :=
  ((latchingShape n).ι ⋙ Over.forget n) ⋙ X

abbrev latchingCocone (X : SimplexCategory ⥤ C) (n : SimplexCategory) :
    Cocone (latchingDiagram X n) where
  pt := X.obj n
  ι :=
    { app := fun j => X.map j.obj.hom
      naturality := by
        intro j k a
        change X.map a.hom.left ≫ X.map k.obj.hom = X.map j.obj.hom ≫ 𝟙 _
        rw [← X.map_comp, Over.w, Category.comp_id] }

noncomputable def latchingMap [HasColimitsOfSize.{0, 0} C]
    (X : SimplexCategory ⥤ C) (n : SimplexCategory) :
    colimit (latchingDiagram X n) ⟶ X.obj n :=
  colimit.desc _ (latchingCocone X n)

noncomputable def relativeLatchingMap [HasColimitsOfSize.{0, 0} C] [HasPushouts C]
    {X Y : SimplexCategory ⥤ C} (f : X ⟶ Y) (n : SimplexCategory) :
    pushout (latchingMap X n)
      (colimMap (Functor.whiskerLeft ((latchingShape n).ι ⋙ Over.forget n) f)) ⟶ Y.obj n :=
  pushout.desc (f.app n) (latchingMap Y n) (by
    apply colimit.hom_ext
    intro j
    rw [latchingMap, latchingMap, colimit.ι_desc_assoc, ι_colimMap_assoc, colimit.ι_desc]
    exact f.naturality j.obj.hom)

def ReedyCofibration [HasColimitsOfSize.{0, 0} C] [HasPushouts C]
    [CategoryWithCofibrations C] {X Y : SimplexCategory ⥤ C} (f : X ⟶ Y) : Prop :=
  ∀ n, Cofibration (relativeLatchingMap f n)

def ReedyCofibrant [HasColimitsOfSize.{0, 0} C] [CategoryWithCofibrations C]
    (X : SimplexCategory ⥤ C) : Prop :=
  ∀ n, Cofibration (latchingMap X n)

def ReedyWeakEquivalence [CategoryWithWeakEquivalences C]
    {X Y : SimplexCategory ⥤ C} (f : X ⟶ Y) : Prop :=
  ∀ n, WeakEquivalence (f.app n)

def homInto (A : C) : (SimplexCategory ⥤ C) ⥤ SSet.{v}ᵒᵖ :=
  (Functor.opHom SimplexCategory C ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ Cᵒᵖ (Type v)).obj (yoneda.obj A)).rightOp

/-- In the Kan–Quillen model structure, weak equivalences factor as an anodyne
extension followed by a trivial Kan fibration. -/
def KanWeakEquivalence {X Y : SSet.{v}} (f : X ⟶ Y) : Prop :=
  ∃ (Z : SSet.{v}) (i : X ⟶ Z) (p : Z ⟶ Y),
    SSet.anodyneExtensions i ∧ I.rlp p ∧ i ≫ p = f

/--
Noel Lundström, https://mathoverflow.net/questions/350002

The first question asks whether for every model category C and fibrant object A
the functor with n-simplices Hom(X_n, A) is left Quillen from the Reedy model
structure on cosimplicial objects to the opposite of simplicial sets. It
explicitly includes preservation of weak equivalences between Reedy cofibrant
objects as a consequence.

The first image specifies the Reedy structure, so latching uses proper
injections in Delta and weak equivalences are levelwise. The image takes the
opposite of the whole simplicial set category. In the usual Kan–Quillen model
structure, the required cofibration and trivial cofibration preservation
therefore translates to horn and boundary lifting, respectively, after reversing
the arrows. Small limits and colimits are part of the model category convention
in Definition 7.1.3 of the book by Hirschhorn cited in the first comment.
https://doi.org/10.1090/surv/099

The first image uses sets as values of Hom(X_n, A). We take these sets in
`Type v` and require limits and colimits for diagrams small in that same
universe. The objects of C live in `Type (max u (v + 1))`, so the object
universe always accommodates the category of all sets in `Type v`.
The parameter u allows larger object collections, and categories presented
in smaller object universes can be transported along the equivalence with
their object lift.

Not stated here: the reference request and the second question about restrictions
on U, which asks for conditions for the quotient comparison without proposing
a particular claim.

Controls. In the discrete model on sets, take X to be the underlying finite
ordinals, Y the constant singleton, and A the two-element set. Enumerating
the four possible edge labels and comparing them with the image of restriction
found two unliftable edges for each endpoint horn. Lean checked the obstruction
against the revised declaration using the discrete model on `ULift.{u} (Type v)`
at arbitrary u and v. The same horn obstruction occurs in Kan–Quillen
simplicial sets for the inclusion of the discrete vertices into each standard
simplex and the discrete two-point object A.
-/
theorem main :
    ∀ (C : Type (max u (v + 1))) [Category.{v} C] [ModelCategory C] [HasLimits C] [HasColimits C]
      (A : C) [IsFibrant A],
      (homInto A).IsLeftAdjoint ∧
        (∀ {X Y : SimplexCategory ⥤ C} (f : X ⟶ Y), ReedyCofibration f →
          J.rlp ((homInto A).map f).unop ∧
            (ReedyWeakEquivalence f → I.rlp ((homInto A).map f).unop)) ∧
        (∀ {X Y : SimplexCategory ⥤ C} (f : X ⟶ Y),
          ReedyCofibrant X → ReedyCofibrant Y → ReedyWeakEquivalence f →
            KanWeakEquivalence ((homInto A).map f).unop) := by
  sorry

end OMA.S_mo_350002
