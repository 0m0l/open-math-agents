import Mathlib.Logic.Equiv.Defs

/-!
# Diaconescu's theorem in type theory with and without propositional extensionality

Source: https://mathoverflow.net/questions/486335

In dependent type theory, the type-theoretic axiom of choice is formulated via propositional
truncation (`Nonempty`) as:
  `∀ (I : Type) (X : I → Type), (∀ i, Nonempty (X i)) → Nonempty (∀ i, X i)`.
The classical Diaconescu proof equates the two inhabited subtypes `U` and `V` of `Bool`
whenever `P` holds, which relies on propositional extensionality (or an equivalent quotient
principle). We formalize four sharp results:
1. `TypeAC → PropExt → LEM`: type-theoretic choice together with propositional extensionality
   implies the law of excluded middle (without needing function extensionality or quotients).
2. `TypeAC → EffectiveBoolQuot → LEM`: without propositional extensionality, effective
   quotients of `Bool` still suffice for type-theoretic choice to imply excluded middle.
3. `FinAC`: finite type-theoretic choice holds constructively for all `Fin n`.
4. Non-extensional countermodel witness: in an intensional universe of propositions where
   propositional extensionality fails, there exists a true proposition `P` whose Diaconescu
   pair `(top, P)` and `(P, top)` stays distinct and admits a choice function selecting
   `false` on `(top, P)` and `true` on `(P, top)`.
-/

namespace OMA.S_mo_486335

/-- Type-theoretic axiom of choice formulated with propositional truncation `Nonempty`. -/
def TypeAC : Prop :=
  ∀ (I : Type) (X : I → Type), (∀ i : I, Nonempty (X i)) → Nonempty (∀ i : I, X i)

/-- Propositional extensionality: logically equivalent propositions are equal. -/
def PropExt : Prop :=
  ∀ (P Q : Prop), (P ↔ Q) → P = Q

/-- Law of excluded middle. -/
def LEM : Prop :=
  ∀ P : Prop, P ∨ ¬P

/-- Effective quotients of `Bool` by arbitrary equivalence relations. -/
def EffectiveBoolQuot : Prop :=
  ∀ (R : Bool → Bool → Prop),
    (∀ a, R a a) →
    (∀ a b, R a b → R b a) →
    (∀ a b c, R a b → R b c → R a c) →
    ∃ (Q : Type) (π : Bool → Q),
      (∀ q : Q, Nonempty { b : Bool // π b = q }) ∧
      (∀ a b : Bool, R a b ↔ π a = π b)

/-- Finite type-theoretic axiom of choice over `Fin n`. -/
def FinAC : Prop :=
  ∀ (n : Nat) (X : Fin n → Type), (∀ i : Fin n, Nonempty (X i)) → Nonempty (∀ i : Fin n, X i)

/-- A model of propositions not assumed to satisfy propositional extensionality. -/
structure IntensionalPropModel where
  Prp : Type
  Holds : Prp → Prop
  top : Prp
  bot : Prp
  or : Prp → Prp → Prp
  not : Prp → Prp
  holds_top : Holds top
  not_holds_bot : ¬ Holds bot
  holds_or : ∀ p q, Holds (or p q) ↔ Holds p ∨ Holds q
  holds_not : ∀ p, Holds (not p) ↔ ¬ Holds p

/-- Subset of `Bool` cut out by a pair `(p₀, p₁)` of propositions in an intensional model. -/
def IntensionalSubset (M : IntensionalPropModel) (p : M.Prp × M.Prp) : Type :=
  { b : Bool // match b with | false => M.Holds p.1 | true => M.Holds p.2 }

theorem main :
    (TypeAC → PropExt → LEM) ∧
    (TypeAC → EffectiveBoolQuot → LEM) ∧
    FinAC ∧
    (∃ (M : IntensionalPropModel) (P : M.Prp),
      M.Holds P ∧
      (M.top, P) ≠ (P, M.top) ∧
      ∃ (f : ∀ p : { q : M.Prp × M.Prp // q = (M.top, P) ∨ q = (P, M.top) },
          IntensionalSubset M p.1),
        (f ⟨(M.top, P), Or.inl rfl⟩).1 = false ∧
        (f ⟨(P, M.top), Or.inr rfl⟩).1 = true) := by
  sorry

end OMA.S_mo_486335
