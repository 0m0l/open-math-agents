import Mathlib

/-!
# Functors preserving Γ-colimits as fixed points of a pointed endofunctor

Source: https://mathoverflow.net/questions/295021

Scope: the explicitly independent “Hope” in the question. A class of selected
colimit cocones is represented as a predicate, with no smallness bound on
the class relative to the universe of sets. A point is a natural
transformation from the identity functor, and being fixed means that its
component at the given functor is an isomorphism.
-/

namespace OMA.S_mo_295021

open CategoryTheory CategoryTheory.Limits

universe u v w

structure Test (C : Type u) [SmallCategory C] (c : C) where
  J : Type v
  [cat : Category.{w} J]
  diagram : J ⥤ C
  legs : diagram ⟶ (Functor.const J).obj c

instance {C : Type u} [SmallCategory C] {c : C} (K : Test.{u, v, w} C c) :
    Category.{w} K.J := K.cat

def Test.cocone {C : Type u} [SmallCategory C] {c : C} (K : Test.{u, v, w} C c) :
    Cocone K.diagram := ⟨c, K.legs⟩

abbrev Family (C : Type u) [SmallCategory C] :=
  (c : C) → Test.{u, v, w} C c → Prop

def Selected {C : Type u} [SmallCategory C] (Γ : Family.{u, v, w} C)
    {c : C} (K : Test.{u, v, w} C c) : Prop :=
  Γ c K ∧ Nonempty (IsColimit K.cocone)

def PreservesFamily {C : Type u} [SmallCategory C] (Γ : Family.{u, v, w} C)
    (F : C ⥤ Type u) : Prop :=
  ∀ c (K : Test.{u, v, w} C c), Selected Γ K → Nonempty (IsColimit (F.mapCocone K.cocone))

theorem main :
    ∀ (C : Type u) [SmallCategory C] (Γ : Family.{u, v, w} C),
    ∃ (T : (C ⥤ Type u) ⥤ (C ⥤ Type u)) (η : 𝟭 (C ⥤ Type u) ⟶ T),
      ∀ F : C ⥤ Type u, IsIso (η.app F) ↔ PreservesFamily Γ F := by
  sorry

end OMA.S_mo_295021
