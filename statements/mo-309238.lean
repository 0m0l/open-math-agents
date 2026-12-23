import Mathlib.Algebra.Order.Quantale

/-!
Source: https://mathoverflow.net/questions/309238
Credit: @Kay0k1

An exact criterion in the posetal enriching context of unital quantales.
Neither symmetry nor integrality is imposed. Composition is written in
travel order, so a presheaf is a left action of the hom matrix. The
presheaf hom is the end of right residuals. The Yoneda equations characterize
presheaves among all families, and the representables give a fully faithful
embedding. For a monotone map of bases, entrywise change of base preserves
all enriched categories iff the map is lax monoidal. In that case it also
transports presheaves and their Yoneda evaluations.

These are a context and a classification of its base changes, not a
classification of arbitrary ambient bicategories or skew-closed structures.
-/

namespace OMA.S_mo_309238

open Quantale

def Enriched {X V : Type} [Monoid V] [LE V] (d : X → X → V) : Prop :=
  (∀ x, 1 ≤ d x x) ∧ ∀ x y z, d x y * d y z ≤ d x z

def Presheaf {X V : Type} [Monoid V] [LE V] (d : X → X → V) (F : X → V) : Prop :=
  ∀ x y, d x y * F y ≤ F x

noncomputable def hom {X V : Type} [Monoid V] [CompleteLattice V] [IsQuantale V]
    (F G : X → V) : V := ⨅ x, F x ⇨ᵣ G x

def Lax {V W : Type} [Monoid V] [Monoid W] [LE W] (u : V → W) : Prop :=
  1 ≤ u 1 ∧ ∀ a b, u a * u b ≤ u (a * b)

theorem main :
    ∀ {V W : Type} [Monoid V] [CompleteLattice V] [IsQuantale V]
      [Monoid W] [CompleteLattice W] [IsQuantale W] (u : V → W), Monotone u →
      (∀ {X : Type} (d : X → X → V), Enriched d →
        Enriched (hom (X := X) (V := V)) ∧
        (∀ F, Presheaf d F ↔ ∀ y, hom (fun x => d x y) F = F y) ∧
        (∀ y z, hom (fun x => d x y) (fun x => d x z) = d y z)) ∧
      (Lax u ↔ ∀ {X : Type} (d : X → X → V), Enriched d →
        Enriched (fun x y => u (d x y))) ∧
      (Lax u → ∀ {X : Type} (d : X → X → V) (F : X → V), Enriched d →
        Presheaf d F → Presheaf (fun x y => u (d x y)) (u ∘ F) ∧
          ∀ y, hom (fun x => u (d x y)) (u ∘ F) = u (hom (fun x => d x y) F)) := by
  sorry

end OMA.S_mo_309238
