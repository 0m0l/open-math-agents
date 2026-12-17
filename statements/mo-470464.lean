import Mathlib

namespace OMA.S_mo_470464

def cohomRel {G H : Type*} [Group G] [Group H] (f g : G → H) : Prop :=
  ∃ x : G, ∃ φ : G → H,
    (∀ a : G, f a = φ (x * a)) ∧ (∀ a : G, g a = φ x * φ a)

def cohomEqv {G H : Type*} [Group G] [Group H] (f g : G → H) : Prop :=
  Relation.EqvGen (cohomRel (G := G) (H := H)) f g

theorem main :
    ∃ (A B C : Type) (instA : Group A) (instB : Group B) (instC : Group C)
      (f g : B → C) (h : A → B),
      @cohomEqv B C instB instC f g ∧
        ¬ @cohomEqv A C instA instC (fun a => f (h a)) (fun a => g (h a)) := by
  sorry

end OMA.S_mo_470464
