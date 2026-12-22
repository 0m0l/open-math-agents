import Mathlib.GroupTheory.Perm.Basic

/-!
# Cardinal representatives from isomorphism representatives of infinite symmetric groups

Source: https://mathoverflow.net/questions/491111

A class function choosing a canonical representative for every cardinality exists if and only if
there is a class function choosing a canonical representative up to group isomorphism for all
abstract full symmetric groups on infinite sets (given only as a carrier with identity and binary
operation, without any specified action, base set, or transpositions).

Infinitude is stated as the absence of a bijection with any `Fin n`. Classical decidability and
unique choice (functional replacement from single-valued total relations) are included as
explicit hypotheses.
-/

namespace OMA.S_mo_491111

def ClassicalDec :=
  ∀ p : Prop, Decidable p

def UniqueChoice : Prop :=
  ∀ (α β : Type) (r : α → β → Prop),
    (∀ a, ∃! b, r a b) → ∃ f : α → β, ∀ a, r a (f a)

def Equipotent (X Y : Type) : Prop :=
  Nonempty (X ≃ Y)

def IsFinite (X : Type) : Prop :=
  ∃ n : ℕ, Equipotent X (Fin n)

def HasCardinalReps : Prop :=
  ∃ rep : Type → Type,
    (∀ X, Equipotent X (rep X)) ∧
    ∀ X Y, Equipotent X Y → rep X = rep Y

structure GroupTable where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier

def symGroup (X : Type) : GroupTable :=
  ⟨Equiv.Perm X, 1, (· * ·)⟩

structure TableIso (G H : GroupTable) where
  toEquiv : G.carrier ≃ H.carrier
  map_one : toEquiv G.one = H.one
  map_mul : ∀ x y, toEquiv (G.mul x y) = H.mul (toEquiv x) (toEquiv y)

def IsInfSym (G : GroupTable) : Prop :=
  ∃ X : Type, ¬ IsFinite X ∧ Nonempty (TableIso (symGroup X) G)

def HasSymGroupReps : Prop :=
  ∃ rep : GroupTable → GroupTable,
    (∀ G, IsInfSym G → Nonempty (TableIso G (rep G))) ∧
    ∀ G H, IsInfSym G → IsInfSym H → Nonempty (TableIso G H) → rep G = rep H

theorem main : ClassicalDec → UniqueChoice → (HasCardinalReps ↔ HasSymGroupReps) := by
  sorry

end OMA.S_mo_491111
