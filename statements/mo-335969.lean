import Mathlib

/-! # CoCartesian vs. locally CoCartesian fibrations
https://mathoverflow.net/questions/335969

We use nerves of posets: diagrams of shape [n] are monotone chains and arrows
between them are pointwise inequalities. In a thin category the factorization
required by the cocartesian universal property is unique whenever it exists.
-/
namespace OMA.S_mo_335969

def Local {P Q : Type} [PartialOrder P] [PartialOrder Q] (p : P →o Q) : Prop :=
  ∀ x q, p x ≤ q → ∃ y, x ≤ y ∧ p y = q ∧ ∀ z, x ≤ z → p z = q → y ≤ z

def Global {P Q : Type} [PartialOrder P] [PartialOrder Q] (p : P →o Q) : Prop :=
  ∀ x q, p x ≤ q → ∃ y, x ≤ y ∧ p y = q ∧ ∀ z, x ≤ z → q ≤ p z → y ≤ z

def diagrams {P Q : Type} [PartialOrder P] [PartialOrder Q] (p : P →o Q) (n : ℕ) :
    (Fin (n+1) →o P) →o (Fin (n+1) →o Q) :=
  ⟨fun x => p.comp x, fun _ _ h i => p.monotone (h i)⟩

theorem main : ∃ (P : Type) (_ : PartialOrder P) (p : P →o Fin 3),
    (∀ n, Local (diagrams p n)) ∧ ¬ Global p := by sorry
end OMA.S_mo_335969
