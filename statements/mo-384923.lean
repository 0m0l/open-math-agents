import Mathlib

/-!
# Strictification for closed bicategories

Source: https://mathoverflow.net/questions/384923
Credit: @bufoproover

A right-closed bicategory has all right extensions: for every 1-cell
`f : a ⟶ b` and every object `z`, precomposition by `f` from the hom-category
`(b ⟶ z)` to `(a ⟶ z)` has a right adjoint. The one-object case is a
right-closed monoidal category. The dual notions involving left extensions
and left and right lifts are not part of the assertion.

The source asks whether there is a coherence theorem for right-closed
bicategories, or whether one follows from an existing result. The proposed
assertion is that every right-closed bicategory is biequivalent to a
strictly right-closed 2-category.

A biequivalence is witnessed by a pseudofunctor inducing equivalences on
all hom-categories and essentially surjective on objects up to adjoint
equivalence. A strictly right-closed 2-category is a strict bicategory with
chosen right adjunctions whose canonical identity and composition
comparisons are identities after transport. The identity comparison is
the mate of the left unitor, and the composition comparison is the mate
of the associator. Each comparison must be the isomorphism induced by an
equality of functors, as expressed below on its components.

The source bicategory has arbitrary object, 1-cell, and 2-cell universes
`u`, `v`, and `w`. The target uses `u` and `w` again and allows `max u v`
for 1-cells so that paths can include intermediate objects.
-/

namespace OMA.S_mo_384923

open CategoryTheory

abbrev precomp.{w, v, u} {B : Type u} [Bicategory.{w, v} B]
    {a b : B} (f : a ⟶ b) (z : B) : (b ⟶ z) ⥤ (a ⟶ z) := by
  first
  | exact ((Bicategory.precomposingCat a b z).obj f).toFunctor
  | exact (Bicategory.precomposing a b z).obj f
  | exact
      { obj := fun k => f ≫ k
        map := fun η => Bicategory.whiskerLeft f η
        map_id := by intros; simp
        map_comp := by intros; simp }

def RightClosed.{w, v, u} (B : Type u) [Bicategory.{w, v} B] : Prop :=
  ∀ (a b z : B) (f : a ⟶ b), (precomp f z).IsLeftAdjoint

def StrictlyRightClosed.{w, v, u} (B : Type u) [Bicategory.{w, v} B] : Prop :=
  ∃ (R : ∀ {a b : B}, (a ⟶ b) → (z : B) → (a ⟶ z) ⥤ (b ⟶ z))
    (adj : ∀ {a b : B} (f : a ⟶ b) (z : B), precomp f z ⊣ R f z),
    (∀ a z : B, ∃ h : 𝟭 (a ⟶ z) = R (𝟙 a) z,
      ∀ k : a ⟶ z,
        (adj (𝟙 a) z).homEquiv k k (Bicategory.leftUnitor k).hom =
          (eqToIso h).hom.app k) ∧
    (∀ (a b c z : B) (f : a ⟶ b) (g : b ⟶ c),
      ∃ h : R f z ⋙ R g z = R (f ≫ g) z,
        ∀ k : a ⟶ z,
          (adj (f ≫ g) z).homEquiv ((R f z ⋙ R g z).obj k) k
            ((Bicategory.associator f g ((R f z ⋙ R g z).obj k)).hom ≫
              ((adj g z).comp (adj f z)).counit.app k) =
            (eqToIso h).hom.app k)

abbrev homFunctor.{w₁, v₁, u₁, w₂, v₂, u₂}
    {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {C : Type u₂} [Bicategory.{w₂, v₂} C]
    (F : Pseudofunctor B C) (a b : B) : (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b) := by
  first
  | exact F.toPrelaxFunctor.mapFunctor a b
  | exact F.toPrelaxFunctor.homFunctor a b
  | exact
      { obj := fun f => F.map f
        map := fun η => F.map₂ η
        map_id := by intro f; first | exact F.map₂_id f | simp
        map_comp := by intro f g h η θ; first | exact F.map₂_comp η θ | simp }

def Biequivalent.{w₁, v₁, u₁, w₂, v₂, u₂}
    (B : Type u₁) [Bicategory.{w₁, v₁} B]
    (C : Type u₂) [Bicategory.{w₂, v₂} C] : Prop :=
  ∃ F : Pseudofunctor B C,
    (∀ a b : B, (homFunctor F a b).IsEquivalence) ∧
    (∀ c : C, ∃ b : B, Nonempty (Bicategory.Equivalence (F.obj b) c))

def Strictification.{w, v, u} : Prop :=
  ∀ (B : Type u) [Bicategory.{w, v} B], RightClosed B →
    ∃ (C : Type u) (bC : Bicategory.{w, max u v} C),
      letI : Bicategory.{w, max u v} C := bC
      Nonempty (Bicategory.Strict C) ∧ StrictlyRightClosed C ∧ Biequivalent B C

theorem main : Strictification := by
  sorry

end OMA.S_mo_384923
