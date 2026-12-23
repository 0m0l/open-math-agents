import Mathlib.ModelTheory.Semantics

/-!
# Does the Weak Power Hypothesis imply the Boolean Prime Ideal Theorem?

Source: Dominic van der Zypen, https://mathoverflow.net/questions/440704.
Formalization: accorneroluca, with Codex (gpt-6).

The implication is evaluated inside each model of ZF. A bijection is a graph
in the model. Its power sets contain exactly the model's subsets. The Boolean
Prime Ideal Theorem is stated in its equivalent ultrafilter form: every proper
filter on a set extends to a maximal proper filter on that set. All such
families, including every candidate extension, are sets in the same model.
For the equivalence over ZF, see Howard and Rubin, *Consequences of the
Axiom of Choice*, Forms 14 and 14 A.

The first-order ZF semantics and ordered pairs are adapted from accorneroluca's
formalization of MathOverflow 512638.
-/

namespace OMA.S_mo_440704

open FirstOrder

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

def setLanguage : Language := ⟨fun _ => Empty, MembershipSymbol⟩

variable {M : Type*}

def holds {k : ℕ} (e : M → M → Prop) (φ : setLanguage.Formula (Fin k))
    (assignment : Fin k → M) : Prop :=
  letI : setLanguage.Structure M := {
    funMap := fun {_} f => nomatch f
    RelMap := fun {_} r => match r with
      | MembershipSymbol.mem => fun args => e (args 0) (args 1) }
  φ.Realize assignment

def emptySet (e : M → M → Prop) (a : M) : Prop := ∀ x, ¬ e x a

def subset (e : M → M → Prop) (a b : M) : Prop := ∀ x, e x a → e x b

def pairSet (e : M → M → Prop) (p a b : M) : Prop :=
  ∀ x, e x p ↔ x = a ∨ x = b

def adjoin (e : M → M → Prop) (result a x : M) : Prop :=
  ∀ z, e z result ↔ e z a ∨ z = x

/-- Separation and replacement range over all first-order formulas with
arbitrarily many parameters. The first free slots hold the input and, for
replacement, the output. -/
structure IsZF (e : M → M → Prop) : Prop where
  extensionality : ∀ a b, (∀ x, e x a ↔ e x b) → a = b
  empty : ∃ a, emptySet e a
  pairing : ∀ a b, ∃ p, pairSet e p a b
  union : ∀ a, ∃ u, ∀ x, e x u ↔ ∃ b, e b a ∧ e x b
  power : ∀ a, ∃ p, ∀ x, e x p ↔ subset e x a
  infinity : ∃ i, (∃ z, emptySet e z ∧ e z i) ∧
    ∀ x, e x i → ∃ s, adjoin e s x x ∧ e s i
  foundation : ∀ a, (∃ x, e x a) → ∃ b, e b a ∧ ∀ x, e x a → ¬ e x b
  separation : ∀ (k : ℕ) (φ : setLanguage.Formula (Fin (k + 1)))
    (params : Fin k → M) (a : M), ∃ b, ∀ x,
      e x b ↔ e x a ∧ holds e φ (Fin.cases x params)
  replacement : ∀ (k : ℕ) (φ : setLanguage.Formula (Fin (k + 2)))
    (params : Fin k → M) (a : M),
    (∀ x, e x a → ∃! y, holds e φ (Fin.cases x (Fin.cases y params))) →
    ∃ b, ∀ y, e y b ↔ ∃ x, e x a ∧ holds e φ (Fin.cases x (Fin.cases y params))

/-- The model's ordered pair is {{x}, {x,y}}. -/
def orderedPair (e : M → M → Prop) (p x y : M) : Prop :=
  ∃ s t, pairSet e s x x ∧ pairSet e t x y ∧ pairSet e p s t

def entry (e : M → M → Prop) (g x y : M) : Prop :=
  ∃ p, e p g ∧ orderedPair e p x y

/-- A graph belonging to the model that gives a bijection from a to b.
The first clause rules out any graph elements outside the product. -/
def equinumerous (e : M → M → Prop) (a b : M) : Prop :=
  ∃ graph,
    (∀ p, e p graph → ∃ x y, e x a ∧ e y b ∧ orderedPair e p x y) ∧
    (∀ x, e x a → ∃! y, entry e graph x y) ∧
    (∀ y, e y b → ∃! x, entry e graph x y)

def powerSet (e : M → M → Prop) (a p : M) : Prop :=
  ∀ x, e x p ↔ subset e x a

/-- This hypothesis ranges over every pair of sets, including empty sets. -/
def weakPowerHypothesis (e : M → M → Prop) : Prop :=
  ∀ x y px py, powerSet e x px → powerSet e y py →
    equinumerous e px py → equinumerous e x y

/-- A proper filter on the internal power set of a. -/
def properFilter (e : M → M → Prop) (a family : M) : Prop :=
  e a family ∧
  (∀ s, e s family → subset e s a ∧ ∃ x, e x s) ∧
  (∀ s t, e s family → subset e s t → subset e t a → e t family) ∧
  ∀ s t, e s family → e t family →
    ∃ intersection, e intersection family ∧
      ∀ x, e x intersection ↔ e x s ∧ e x t

def booleanPrimeIdealTheorem (e : M → M → Prop) : Prop :=
  ∀ a f, properFilter e a f →
    ∃ u, properFilter e a u ∧ subset e f u ∧
      ∀ v, properFilter e a v → subset e u v → u = v

theorem main : ∀ (M : Type*) (_ : Nonempty M) (e : M → M → Prop),
    IsZF e → weakPowerHypothesis e → booleanPrimeIdealTheorem e := by
  sorry

end OMA.S_mo_440704
