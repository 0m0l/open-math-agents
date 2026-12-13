import Mathlib

/-!
# Does fReR₀ prove existence of Cartesian products?
Source: https://mathoverflow.net/questions/185143

The question asks for derivability of Cartesian products without foundation,
using the one-variable flat restricted replacement scheme. The answer is no.
A countermodel over Quine atoms satisfies even flat replacement for every
first-order membership formula, so in particular it satisfies the bounded
instances from the question. In it the set of all atoms has no Cartesian square.
The page comments distinguish the theory with foundation; they do not give
a countermodel to the theory in the question.
-/

namespace OMA.S_mo_185143

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

def membershipLanguage : FirstOrder.Language :=
  ⟨fun _ => Empty, MembershipSymbol⟩

def membershipStructure (M : Type 1) (m : M → M → Prop) :
    membershipLanguage.Structure M where
  funMap f := Empty.elim f
  RelMap
    | .mem => fun v => m (v 0) (v 1)

def IsPair {M : Type 1} (m : M → M → Prop) (a b p : M) : Prop :=
  ∀ z, m z p ↔ z = a ∨ z = b

def IsOrderedPair {M : Type 1} (m : M → M → Prop) (a b p : M) : Prop :=
  ∃ s t, IsPair m a a s ∧ IsPair m a b t ∧ IsPair m s t p

theorem main :
    ∃ (M : Type 1) (m : M → M → Prop),
      letI := membershipStructure M m
      (∀ a b, (∀ z, m z a ↔ m z b) → a = b) ∧
      (∃ e, ∀ z, ¬ m z e) ∧
      (∀ a b, ∃ p, IsPair m a b p) ∧
      (∀ a, ∃ u, ∀ z, m z u ↔ ∃ v, m v a ∧ m z v) ∧
      (∀ (n : ℕ) (φ : membershipLanguage.Formula (Fin (n + 2)))
        (p : Fin n → M) (a c : M),
        (∀ x, m x a → ∃! y, φ.Realize (Fin.cons x (Fin.cons y p)) ∧
          ∀ z, m z y → m z c) →
        ∃ b, ∀ y, m y b ↔
          ∃ x, m x a ∧ φ.Realize (Fin.cons x (Fin.cons y p)) ∧
            ∀ z, m z y → m z c) ∧
      (∃ a b, ¬ ∃ c, ∀ p, m p c ↔
        ∃ x y, m x a ∧ m y b ∧ IsOrderedPair m x y p) := by
  sorry

end OMA.S_mo_185143
