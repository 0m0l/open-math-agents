import Mathlib

/- Source: https://mathoverflow.net/questions/233007 -/

namespace OMA.S_mo_233007

open CategoryTheory HomotopicalAlgebra
open scoped Topology
abbrev Q (n : ℕ) := Fin (n+1) → unitInterval
def based {n : ℕ} {X : Type} [TopologicalSpace X] (x : X) (a : C(Q n,X)) : Prop :=
  ∀ z ∈ Cube.boundary (Fin (n+1)), a z = x
def weakHE {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) : Prop :=
  (∀ y, ∃ x, Joined (f x) y) ∧
  (∀ x y, Joined (f x) (f y) → Joined x y) ∧
  ∀ (n : ℕ) (x : X),
    (∀ b : C(Q n,Y), based (f x) b →
        ∃ a : C(Q n,X), based x a ∧ (f.comp a).HomotopicRel b (Cube.boundary (Fin (n+1)))) ∧
    (∀ a b : C(Q n,X), based x a → based x b →
        (f.comp a).HomotopicRel (f.comp b) (Cube.boundary (Fin (n+1))) →
        a.HomotopicRel b (Cube.boundary (Fin (n+1))))

theorem main :
    ∃ M : ModelCategory TopCat,
  letI : ModelCategory TopCat := M
  (∀ X : TopCat, IsCofibrant X) ∧
    (∀ {X Y : TopCat} (f : X ⟶ Y), WeakEquivalence f ↔ weakHE f.hom) := by
  sorry

end OMA.S_mo_233007
