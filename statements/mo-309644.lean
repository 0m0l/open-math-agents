import Mathlib

/-!
# How to decide if a recursive addition of subsets after certain formula would terminate?

Source: https://mathoverflow.net/questions/309644
Credit: @marcusbuffett
-/

namespace OMA.S_mo_309644

open scoped BigOperators

open Set

def seed (α : Type) : Set (Set α) :=
  range fun a : α => ({a} : Set α)

def outputs {α : Type} {n : ℕ} (f : (Fin n → Set α) → Set α)
    (S : Set (Set α)) : Set (Set α) :=
  {v | ∃ z : Fin n → Set α, (∀ i, z i ∈ S) ∧ f z = v}

def stage {α : Type} (step : Set (Set α) → Set (Set α)) : ℕ → Set (Set α)
  | 0 => seed α
  | j + 1 => stage step j ∪ step (stage step j)

def joint {α : Type} {n m : ℕ} (f : (Fin n → Set α) → Set α)
    (g : (Fin m → Set α) → Set α) (S : Set (Set α)) : Set (Set α) :=
  outputs f S ∪ outputs g S

-- At the first infinite ordinal the stages are united. For finite A,
-- the strict successor-cardinal cutoff allows exactly the stages j ≤ |A|.
def terminates {α : Type} (step : Set (Set α) → Set (Set α)) : Prop :=
  (Finite α ∧ ∃ j ≤ Nat.card α, stage step (j + 1) = stage step j) ∨
  (Infinite α ∧ step (⋃ j, stage step j) ⊆ ⋃ j, stage step j)

def obtainable (α : Type) : Set (Set α) :=
  {s | ∃ (n : ℕ) (f : (Fin n → Set α) → Set α),
    terminates (outputs f) ∧ ∃ j, s ∈ stage (outputs f) j}

theorem main :
    (∀ (α : Type) (n : ℕ) (f : (Fin n → Set α) → Set α),
      terminates (outputs f) ↔
        Infinite α ∨ stage (outputs f) (Nat.card α + 1) =
          stage (outputs f) (Nat.card α)) ∧
    (¬ ∀ (α : Type) (n m : ℕ) (f : (Fin n → Set α) → Set α)
      (g : (Fin m → Set α) → Set α),
      terminates (outputs f) → terminates (outputs g) → terminates (joint f g)) ∧
    (¬ ∀ α : Type, Cardinal.mk (obtainable α) = Cardinal.mk α) := by
  sorry

end OMA.S_mo_309644
