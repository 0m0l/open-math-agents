import Mathlib

namespace OMA.S_mo_393592

universe u

/-- A closure existentially packages its environment type, its environment
value, and code that takes the environment as an explicit input. -/
abbrev Pack (A B : Type u) := Σ E : Type u, E × (E → A → B)

/-- The generating coend relation: moving an environment map from the code
side to the environment-value side. -/
def packRel {A B : Type u} (p q : Pack A B) : Prop :=
  ∃ g : p.1 → q.1, g p.2.1 = q.2.1 ∧
    ∀ x a, p.2.2 x a = q.2.2 (g x) a

def packSetoid (A B : Type u) : Setoid (Pack A B) where
  r := Relation.EqvGen (packRel (A := A) (B := B))
  iseqv := Relation.EqvGen.is_equivalence _

def packEval {A B : Type u} (p : Pack A B) : A → B := p.2.2 p.2.1

def unitPack {A B : Type u} (f : A → B) : Pack A B :=
  ⟨PUnit, PUnit.unit, fun _ => f⟩

/-- Curry–Howard counterpart of closure conversion.
Source: https://mathoverflow.net/questions/393592

At the level of propositions the closure package is an existential, introduced
by packaging the environment and eliminated by applying the code to it. At
the level of types, the coend quotient of the corresponding dependent sum is
isomorphic to the function type by this same evaluation, with inverse given
by the unit environment. -/
theorem main :
    (∀ A B : Prop, (∃ E : Prop, E ∧ (E → A → B)) ↔ (A → B)) ∧
    (∀ A B : Type u, ∃ e : Quotient (packSetoid A B) ≃ (A → B),
      (∀ p : Pack A B, e (Quotient.mk (packSetoid A B) p) = packEval p) ∧
      (∀ f : A → B, e.symm f = Quotient.mk (packSetoid A B) (unitPack f))) := by
  sorry

end OMA.S_mo_393592
