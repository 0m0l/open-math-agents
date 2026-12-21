import Mathlib

/-!
# Diagrams of cofibrations over a finite contractible poset: when are they projectively cofibrant?
Source: https://mathoverflow.net/questions/70612

The asker asks when a diagram of cofibrations F : P ⥤ M (every F(p) cofibrant, every F(f) a
cofibration) is projectively cofibrant, i.e. when ∅ → F has the left lifting property with
respect to all objectwise trivial fibrations. They are specifically interested in M = sSet and
P a poset, and in an edit they add the conditions that P is finite and Thomason-contractible
(its nerve is weakly contractible), hoping these conditions help.

We answer for the simplest finite contractible poset that is not a chain, P = {a, b < c}
(it has a greatest element c, so its nerve is a cone and is contractible):
* a diagram of cofibrations F : P ⥤ sSet is projectively cofibrant if and only if the images
  of F(a) and F(b) in F(c) are disjoint (this is the condition that the latching map
  F(a) ⊔ F(b) ⟶ F(c) be a cofibration);
* consequently finiteness and contractibility of P do not suffice: there is a diagram of
  cofibrations on P that is not projectively cofibrant (for instance the constant diagram at a
  point).

Conventions, all standard for simplicial sets:
* cofibrations of simplicial sets are the monomorphisms (Mathlib's `CategoryWithCofibrations`
  instance on `SSet`); every simplicial set is cofibrant, so a diagram of cofibrations is a
  diagram all of whose transition maps are monomorphisms;
* trivial fibrations of simplicial sets are the maps with the right lifting property against
  the boundary inclusions ∂Δ[n] ⟶ Δ[n] (Mathlib's generating cofibrations
  `SSet.modelCategoryQuillen.I`), the usual characterization of trivial Kan fibrations;
* the poset P is a category in Mathlib's standard way (a morphism p ⟶ q is a proof of p ≤ q).
-/

namespace OMA.S_mo_70612

open CategoryTheory

/-- Trivial fibrations of simplicial sets: right lifting property against ∂Δ[n] ⟶ Δ[n]. -/
def IsTrivialFibration {X Y : SSet.{0}} (f : X ⟶ Y) : Prop :=
  SSet.modelCategoryQuillen.I.rlp f

/-- `F` is projectively cofibrant: the map from the initial diagram to `F` has the left lifting
property against all objectwise trivial fibrations, i.e. every map from `F` to the target of an
objectwise trivial fibration lifts through it. -/
def IsProjectivelyCofibrant {P : Type} [Category P] (F : P ⥤ SSet.{0}) : Prop :=
  ∀ (X Y : P ⥤ SSet.{0}) (π : X ⟶ Y), (∀ p, IsTrivialFibration (π.app p)) →
    ∀ g : F ⟶ Y, ∃ h : F ⟶ X, h ≫ π = g

/-- `F` is a diagram of cofibrations: all its transition maps are monomorphisms. -/
def IsDiagramOfCofibrations {P : Type} [Category P] (F : P ⥤ SSet.{0}) : Prop :=
  ∀ ⦃p q : P⦄ (f : p ⟶ q), Mono (F.map f)

/-- The three-element poset {a, b < c}. -/
inductive Cospan
  | a
  | b
  | c
  deriving DecidableEq

instance : PartialOrder Cospan where
  le x y := x = y ∨ y = Cospan.c
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl
    · rfl
    · rcases hyx with h | h
      · exact h.symm
      · exact h

instance : Fintype Cospan := ⟨{Cospan.a, Cospan.b, Cospan.c}, fun x => by cases x <;> simp⟩

/-- the arrow a ⟶ c -/
def ac : Cospan.a ⟶ Cospan.c := homOfLE (Or.inr rfl)

/-- the arrow b ⟶ c -/
def bc : Cospan.b ⟶ Cospan.c := homOfLE (Or.inr rfl)

theorem main :
    (∀ p : Cospan, p ≤ Cospan.c) ∧
    (∀ F : Cospan ⥤ SSet.{0}, IsDiagramOfCofibrations F →
      (IsProjectivelyCofibrant F ↔
        ∀ (n : SimplexCategoryᵒᵖ) (x : (F.obj Cospan.a).obj n) (y : (F.obj Cospan.b).obj n),
          (F.map ac).app n x ≠ (F.map bc).app n y)) ∧
    ∃ F : Cospan ⥤ SSet.{0}, IsDiagramOfCofibrations F ∧ ¬ IsProjectivelyCofibrant F := by
  sorry

end OMA.S_mo_70612
