import Mathlib

/-!
Source: https://mathoverflow.net/questions/391026

The question asks for examples of properties preserved when a functor has an adjoint,
induces a simplicial homotopy equivalence on nerves, or induces a weak homotopy
equivalence on nerves. The connected components of a category, defined by zigzags
of morphisms, are preserved in each case. In addition, as Maxime Ramzi notes in
the comments, if the source of a functor with either adjoint has both an initial
and a terminal object, the target has at least one of them.

Weak homotopy equivalence of simplicial sets is defined using geometric realization.
A map of spaces is a weak homotopy equivalence if it is bijective on path components
and induces isomorphisms on all positive homotopy groups at all source basepoints.
The latter condition is expressed as bijectivity of the maps induced by composition.
-/

namespace OMA.S_mo_391026

open CategoryTheory CategoryTheory.Limits
open scoped Topology Topology.Homotopy

universe u

/-- The map on path components induced by a continuous map. -/
def pathComponentMap {X Y : TopCat.{u}} (f : X ⟶ Y) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (by
      intro x y p
      exact ZerothHomotopy.sound (p.map f.hom.continuous))

/-- The map on based homotopy groups induced by a continuous map. -/
def homotopyGroupMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (x : X) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x) :=
  Quotient.map
    (fun p : Ω^ (Fin n) X x =>
      (⟨f.hom.comp p.1, fun y hy => congrArg (fun z => f z) (p.2 y hy)⟩ :
        Ω^ (Fin n) Y (f x)))
    (by
      intro a b h
      exact ContinuousMap.HomotopicRel.comp_continuousMap h f.hom)

/-- A weak homotopy equivalence on geometric realizations. -/
def WeakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  Function.Bijective (pathComponentMap (SSet.toTop.map f)) ∧
    ∀ (n : ℕ) (x : SSet.toTop.obj X),
      Function.Bijective (homotopyGroupMap (SSet.toTop.map f) (n + 1) x)

/-- The homotopies may point in either direction. -/
def DirectHomotopy {X Y : SSet.{u}} (f g : X ⟶ Y) : Prop :=
  Nonempty (SSet.Homotopy f g) ∨ Nonempty (SSet.Homotopy g f)

/-- A map of simplicial sets has a simplicial homotopy inverse. -/
def HasHomotopyInverse {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, DirectHomotopy (f ≫ g) (𝟙 X) ∧ DirectHomotopy (g ≫ f) (𝟙 Y)

/-- A functor has an adjoint in either direction. -/
def HasAdjoint {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) : Prop :=
  (∃ G : D ⥤ C, Nonempty (F ⊣ G)) ∨ (∃ G : D ⥤ C, Nonempty (G ⊣ F))

theorem main :
    ∀ {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D),
    (HasAdjoint F → Function.Bijective F.mapConnectedComponents ∧
      (HasInitial C → HasTerminal C → HasInitial D ∨ HasTerminal D)) ∧
    (HasHomotopyInverse (nerveMap F) → Function.Bijective F.mapConnectedComponents) ∧
    (WeakEquivalence (nerveMap F) → Function.Bijective F.mapConnectedComponents) := by
  sorry

end OMA.S_mo_391026
