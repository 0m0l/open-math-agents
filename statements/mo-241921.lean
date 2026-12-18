import Mathlib
/-! # Yoneda embedding and Horn sentences
Source: https://mathoverflow.net/questions/241921

Diagrammatic formulation: D supplies the object and arrow variables and their
composition laws. A sequent is a conjunction implying a conjunction; the
atoms include universal cones and unique factorization through a mono.
-/
open CategoryTheory CategoryTheory.Limits
universe v u w z
namespace OMA.S_mo_241921
inductive Atom (D : Type u) [Category.{v} D] : Type (max u v (w+1))
  | equation {A B : D} (f g : A ⟶ B)
  | mono {A B : D} (f : A ⟶ B)
  | iso {A B : D} (f : A ⟶ B)
  | limit {J : Type w} [Category.{w} J] (K : J ⥤ D) (c : Cone K)
  | factor {A S B : D} (f : A ⟶ B) (s : S ⟶ B)

def Atom.Holds {D : Type u} [Category.{v} D] {C : Type*} [Category C]
    (F : D ⥤ C) : Atom.{v,u,w} D → Prop
  | .equation f g => F.map f = F.map g
  | .mono f => Mono (F.map f)
  | .iso f => IsIso (F.map f)
  | @Atom.limit _ _ J inst K c => Nonempty (IsLimit (F.mapCone c))
  | .factor f s => Mono (F.map s) ∧ ∃ t, t ≫ F.map s = F.map f

theorem main : ∀ (D : Type u) [Category.{v} D]
    (premises conclusions : Set (Atom.{v,u,w} D)),
    (∀ F : D ⥤ Type v,
      (∀ a ∈ premises, a.Holds F) → ∀ a ∈ conclusions, a.Holds F) →
    ∀ {C : Type z} [Category.{v} C] (F : D ⥤ C),
      (∀ a ∈ premises, a.Holds F) → ∀ a ∈ conclusions, a.Holds F := by
  sorry
end OMA.S_mo_241921
