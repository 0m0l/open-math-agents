import Mathlib

/-!
# Collection, Replacement, and Separation in set-theoretic structures

Source: https://mathoverflow.net/questions/464544

The discussion compares the Collection and Replacement axiom schemes in relation to Separation:
1. Collection together with Separation implies Replacement.
2. Replacement together with the Empty Set axiom implies Separation.
3. Collection together with the Empty Set axiom does not imply Separation or Replacement.
-/

namespace OMA.S_mo_464544

/-- A set-theoretic structure `(U, mem)` has an empty set. -/
def HasEmpty {U : Type*} (mem : U → U → Prop) : Prop :=
  ∃ e : U, ∀ x : U, ¬ mem x e

/-- The Separation scheme for a membership relation `mem`. -/
def Separation {U : Type*} (mem : U → U → Prop) : Prop :=
  ∀ (a : U) (P : U → Prop), ∃ b : U, ∀ x : U, mem x b ↔ mem x a ∧ P x

/-- The Replacement scheme for a membership relation `mem`. -/
def Replacement {U : Type*} (mem : U → U → Prop) : Prop :=
  ∀ (a : U) (φ : U → U → Prop),
    (∀ x : U, mem x a → ∃! y : U, φ x y) →
      ∃ b : U, ∀ y : U, mem y b ↔ ∃ x : U, mem x a ∧ φ x y

/-- The Collection scheme for a membership relation `mem`. -/
def Collection {U : Type*} (mem : U → U → Prop) : Prop :=
  ∀ (a : U) (φ : U → U → Prop),
    (∀ x : U, mem x a → ∃ y : U, φ x y) →
      ∃ b : U, ∀ x : U, mem x a → ∃ y : U, mem y b ∧ φ x y

/-- Collection + Separation implies Replacement; Replacement + Empty Set implies Separation;
and Collection + Empty Set alone implies neither Separation nor Replacement. -/
theorem main :
    (∀ {U : Type} (mem : U → U → Prop),
      Collection mem → Separation mem → Replacement mem) ∧
    (∀ {U : Type} (mem : U → U → Prop),
      Replacement mem → HasEmpty mem → Separation mem) ∧
    (∃ (U : Type) (mem : U → U → Prop),
      HasEmpty mem ∧ Collection mem ∧ ¬ Separation mem ∧ ¬ Replacement mem) := by
  sorry

end OMA.S_mo_464544
